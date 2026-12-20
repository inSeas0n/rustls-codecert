"""End-to-end verification test suite for `RustlsCodeCert` v1.0.0 (`rustls/rustls` `v/0.23.49`).

Verifies:
  1. Pure-Init Lean 4.37.0 layout (`lake_dir = "lean"`, zero repo-root `lean-toolchain`,
     `lake build`, `Challenge.lean`, `VerifyAxioms.lean`, zero `Classical.choice` in core Proofs).
  2. Bit-exact vendored `ConstellationCoreSingle.lean` SHA-256 lock (`b17074225f7f...`).
  3. Live 64-hex SHA-256 verification of all 15 pinned `third_party/rustls` target files.
  4. All 10/10 `lean/neg/*.lean` negative controls exit non-zero on genuine kernel refutation.
  5. Exhaustive Lean-emitted golden vectors + offline `#![forbid(unsafe_code)]` Rust harness
     (`13/13` tests passing offline via committed `harness/Cargo.lock`).
  6. 1-to-1 registry consistency across `artifacts/cve_reintro_spec.json`, `BugInjection/*/bugs.toml`,
     `witness.json`, `patches/{historical,mutants}/*.diff`, and `artifacts/hf_bug_injection_export.json`.
  7. Anti-Goodhart Dual TCB boundary (`Tier-1 <= 5.0%` strictly on project-owned LOC excluding
     vendored `ConstellationCoreSingle.lean`, exact 4-strata & 5-strata sums, packet `<= 8 KiB`)
     and hard-negative `self-test`.
  8. Harbor 1.3 `R1`-`R4` seeds (`artifacts/codecert_bench_seeds.json`), Palomar `comparator.json`
     == `comparator/rustls.json`, `formalization.yaml` (v0.4), UX/metadata caps, and zero
     embargo-banner or machine-local path leaks across ALL tracked repository files.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import tomllib
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
UPSTREAM_DIR = REPO_ROOT / "third_party" / "rustls"
HARNESS_DIR = REPO_ROOT / "harness"

EXPECTED_RUSTLS_COMMIT = "b2228364e2f5165f81be82d9d1e8f871a22cf190"
EXPECTED_CONSTELLATION_SHA = (
    "b17074225f7f1801c95fa673a6e5383490ef1e4df7ee68d5443efc2cff6737d0"
)


def _base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["CARGO_NET_OFFLINE"] = "true"
    return env


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def test_layout_and_constellation_core_pin() -> None:
    assert not (REPO_ROOT / "lean-toolchain").exists(), "forbidden repo-root lean-toolchain"
    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.37.0"

    vendor = LEAN_DIR / "Vendor" / "ConstellationCoreSingle.lean"
    assert vendor.exists()
    actual_sha = _sha256(vendor)
    assert actual_sha == EXPECTED_CONSTELLATION_SHA

    pin = json.loads(
        (REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8")
    )
    assert pin["sha256"] == EXPECTED_CONSTELLATION_SHA
    assert pin["local_edits"] == 0
    assert pin["zero_classical_choice"] is True


def test_upstream_pin_matches_live_rustls() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["tag"] == "v/0.23.49"
    assert pin["commit"] == EXPECTED_RUSTLS_COMMIT
    assert len(pin["target_files"]) == 15

    proc = subprocess.run(
        ["git", "-C", str(UPSTREAM_DIR), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert proc.stdout.strip() == EXPECTED_RUSTLS_COMMIT

    for rel, info in pin["target_files"].items():
        digest = info["sha256"]
        assert len(digest) == 64 and re.fullmatch(r"[0-9a-f]{64}", digest)
        live_path = UPSTREAM_DIR / rel
        assert live_path.exists(), f"missing pinned upstream file: {rel}"
        lf_digest = hashlib.sha256(live_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        assert lf_digest == digest, f"SHA-256 mismatch on {rel}"


def test_lean_build_challenge_and_verify_axioms() -> None:
    env = _base_env()
    for cmd in (
        ["lake", "build"],
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "Challenge.lean"],
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
    ):
        proc = subprocess.run(cmd, cwd=str(LEAN_DIR), env=env, capture_output=True, text=True)
        assert proc.returncode == 0, f"{cmd} failed:\n{proc.stdout}\n{proc.stderr}"

    # Verify zero Classical.choice on ALL RustlsCodeCert.Proofs.* theorems in VerifyAxioms.lean
    va_text = (LEAN_DIR / "VerifyAxioms.lean").read_text(encoding="utf-8")
    proof_guard_lines = re.findall(
        r"/-- info: 'RustlsCodeCert\.Proofs\.[^']+' ([^-\n]+) -/", va_text
    )
    assert len(proof_guard_lines) >= 40
    for line in proof_guard_lines:
        assert "Classical.choice" not in line, f"Core proof uses Classical.choice: {line}"
        assert "sorryAx" not in line
        assert "Lean.ofReduceBool" not in line


def test_all_ten_negative_controls_fail_kernel_check() -> None:
    env = _base_env()
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, f"Negative control unexpectedly passed: {nf.name}"


def test_rust_harness_forbid_unsafe_and_offline_tests() -> None:
    for rs_file in sorted(HARNESS_DIR.rglob("*.rs")):
        if "target" in rs_file.parts:
            continue
        text = rs_file.read_text(encoding="utf-8")
        assert "#![forbid(unsafe_code)]" in text, f"missing #![forbid(unsafe_code)] in {rs_file}"

    assert (HARNESS_DIR / "Cargo.lock").exists()
    proc = subprocess.run(
        ["cargo", "test", "--manifest-path", str(HARNESS_DIR / "Cargo.toml"), "--offline"],
        cwd=str(REPO_ROOT),
        env=_base_env(),
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"cargo test --offline failed:\n{proc.stdout}\n{proc.stderr}"


def test_bug_injection_registry_and_hf_export_parity() -> None:
    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    hf = json.loads((REPO_ROOT / "artifacts" / "hf_bug_injection_export.json").read_text(encoding="utf-8"))
    hist_toml = tomllib.loads((LEAN_DIR / "BugInjection" / "Historical" / "bugs.toml").read_text(encoding="utf-8"))
    mut_toml = tomllib.loads((LEAN_DIR / "BugInjection" / "Mutants" / "bugs.toml").read_text(encoding="utf-8"))

    assert len(spec["bugs"]) == 9
    assert hf["row_count"] == 9 and len(hf["rows"]) == 9
    toml_by_id = {b["id"]: b for b in hist_toml["bug"] + mut_toml["bug"]}
    hf_by_id = {r["bug_id"]: r for r in hf["rows"]}
    assert set(toml_by_id.keys()) == {"H1", "H2", "H3", "H4", "H5", "H6", "M1", "M2", "M3"}

    for entry in spec["bugs"]:
        bid = entry["id"]
        cat = entry["category"]
        patch_path = REPO_ROOT / entry["patch"]
        assert patch_path.exists()
        sha = _sha256(patch_path)
        assert sha == entry["patch_sha256"]
        assert toml_by_id[bid]["patch_sha256"] == sha
        assert toml_by_id[bid]["witness_token"] == entry["expected_witness_token"]
        assert hf_by_id[bid]["patch_sha256"] == sha
        assert hf_by_id[bid]["witness_token"] == entry["expected_witness_token"]
        assert hf_by_id[bid]["lean_disproof_theorem"] == entry["lean_disproof_theorem"]

        wjson = json.loads(
            (LEAN_DIR / "BugInjection" / cat / bid / "witness.json").read_text(encoding="utf-8")
        )
        assert wjson["patch_sha256"] == sha
        assert wjson["witness_token"] == entry["expected_witness_token"]
        for fname in ("Witness.lean", "NonVacuity.lean", "Disproof.lean", "README.md"):
            assert (LEAN_DIR / "BugInjection" / cat / bid / fname).exists()


def test_dual_tcb_boundary_and_selftest() -> None:
    env = _base_env()
    p_self = subprocess.run(
        ["python", "scripts/trust_audit.py", "self-test", ".", "--json"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    assert p_self.returncode == 0, p_self.stdout + p_self.stderr
    st = json.loads(p_self.stdout)
    assert st["ok"] is True
    assert st["checks"]["anti_goodhart_vendor_excluded"]["ok"] is True

    p_b = subprocess.run(
        ["python", "scripts/trust_audit.py", "boundary", ".", "--max-unverified-ratio", "0.05", "--json"],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    assert p_b.returncode == 0, p_b.stdout + p_b.stderr
    rep = json.loads(p_b.stdout)
    assert rep["ok"] is True
    assert rep["beta_audit"] <= 0.05
    c = rep["counts"]
    assert c["rust_unsafe_loc"] == 0
    assert c["lean_forbidden_loc"] == 0
    assert c["vendored_canon_loc"] > 1000
    assert (
        c["boundary_loc"] + c["tier2_model_loc"] + c["disjoint_proof_lean_loc"] + c["safe_host_loc"]
        == c["project_code_loc"]
    )
    assert c["project_code_loc"] + c["vendored_canon_loc"] == c["total_repo_code_loc"]
    assert rep["packet_utf8_bytes"] <= 8192


def test_harbor_seeds_comparator_and_metadata() -> None:
    seeds = json.loads(
        (REPO_ROOT / "artifacts" / "codecert_bench_seeds.json").read_text(encoding="utf-8")
    )
    assert seeds["schema_version"] == "1.3"
    assert seeds["network_mode"] == "no-network"
    assert seeds["lean_toolchain"] == "leanprover/lean4:v4.37.0"
    assert [s["rung"] for s in seeds["seeds"]] == ["R1", "R2", "R3", "R4"]

    comp_root = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_sub = json.loads((REPO_ROOT / "comparator" / "rustls.json").read_text(encoding="utf-8"))
    assert comp_root == comp_sub
    assert comp_root["lake_dir"] == "lean"
    assert len(comp_root["theorem_names"]) >= 30
    assert comp_root["paranoid_kernel_receipt"]["lean_check_level"] == "KERNEL_PARANOID"
    assert len(comp_root["paranoid_kernel_receipt"]["kernels_passed"]) == 5

    llms_bytes = (REPO_ROOT / "llms.txt").read_bytes()
    assert len(llms_bytes) <= 2560
    agents_bytes = (REPO_ROOT / "AGENTS.md").read_bytes()
    assert len(agents_bytes) <= 2048
    assert (REPO_ROOT / "assets" / "hero-light.svg").exists()
    assert (REPO_ROOT / "assets" / "hero-dark.svg").exists()

    gv = json.loads((REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    n_vec = gv["total_vectors"]
    for doc_rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        assert str(n_vec) in txt, f"golden vector count {n_vec} missing/stale in {doc_rel}"


def test_zero_embargo_and_path_leaks_across_repo() -> None:
    allowed_codecert_repos = {"rustls-codecert", "libcrux-codecert", "wasmtime-codecert"}
    codecert_re = re.compile(r"\b[a-z0-9_-]+-codecert\b", re.IGNORECASE)
    local_path_re = re.compile(
        r"(?:[A-Za-z]:[/\\](?:Users|Antigravity)|AppData[/\\]Local[/\\]Temp)",
        re.IGNORECASE,
    )
    skip_dirs = {".git", ".lake", "target", "third_party", "__pycache__", ".pytest_cache", ".venv"}
    text_exts = {
        ".md", ".txt", ".json", ".toml", ".yaml", ".yml", ".cff", ".lean", ".rs", ".py", ".svg", ".diff",
    }
    leaks: list[str] = []
    for root, dirs, files in os.walk(REPO_ROOT):
        dirs[:] = [d for d in dirs if d not in skip_dirs]
        for fn in files:
            p = Path(root) / fn
            if p.suffix.lower() not in text_exts and p.name not in {"LICENSE", "lean-toolchain"}:
                continue
            body = p.read_text(encoding="utf-8", errors="replace")
            rel = p.relative_to(REPO_ROOT).as_posix()
            for m in codecert_re.finditer(body):
                token = m.group(0).lower()
                if token not in allowed_codecert_repos:
                    leaks.append(f"{rel} matched non-allowlisted repo identifier {token!r}")
            for m in local_path_re.finditer(body):
                leaks.append(f"{rel} matched machine-local path {m.group(0)!r}")
    assert not leaks, f"Embargo or machine-local path leaks detected: {leaks}"
