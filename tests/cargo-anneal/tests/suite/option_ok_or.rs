// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::ffi::OsStr;

use crate::helpers::{
    expect_failed, expect_verified, run_verify_inv, stage_work_files, verify_invocation,
};

#[test]
fn option_ok_or_imported_mir_verifies() {
    let staged = stage_work_files(
        "anneal-option-ok-or-",
        &[
            ("lib.rs", include_bytes!("../fixtures/option_ok_or/lib.rs")),
            ("Spec.lean", include_bytes!("../fixtures/option_ok_or/Spec.lean")),
            ("Proof.lean", include_bytes!("../fixtures/option_ok_or/Proof.lean")),
        ],
    );
    let inv = verify_invocation(&[
        OsStr::new("rustc"),
        OsStr::new("lib.rs"),
        OsStr::new("--crate-name"),
        OsStr::new("option_ok_or"),
        OsStr::new("--edition"),
        OsStr::new("2024"),
        OsStr::new("--select"),
        OsStr::new("selected"),
        OsStr::new("--spec-file"),
        OsStr::new("Spec=Spec.lean"),
        OsStr::new("--proof-file"),
        OsStr::new("Proof=Proof.lean"),
    ]);
    let run = run_verify_inv(&staged, &inv);
    let receipt = expect_verified(&run, "selected_unit_verified", true);
    assert!(receipt.taint_reasons.is_empty(), "{receipt:?}");

    let bad_spec = include_str!("../fixtures/option_ok_or/Spec.lean")
        .replace("| some v => .adtVal 0", "| some v => .adtVal 1");
    let bad = stage_work_files(
        "anneal-option-ok-or-wrong-branch-",
        &[
            ("lib.rs", include_bytes!("../fixtures/option_ok_or/lib.rs")),
            ("Spec.lean", bad_spec.as_bytes()),
            ("Proof.lean", include_bytes!("../fixtures/option_ok_or/Proof.lean")),
        ],
    );
    let bad_run = run_verify_inv(&bad, &inv);
    expect_failed(&bad_run, 1, "proof_failed", Some("audit"), "Proof.lean");
}
