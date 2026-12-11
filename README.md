# Elliptic Codes Beyond Johnson

Lean 4 formalization and SageMath verification scripts for the paper *[**"Elliptic Codes Beyond Johnson**"](./paper/elliptic_codes_beyond_johnson.pdf) by Giuseppe Vitto*.

## Overview

This repository provides a machine-checked Lean 4 development of list decoding up to capacity and polynomial-error mutual correlated agreement (MCA) for full one-point elliptic curve codes on arbitrary prescribed evaluation domains, together with SageMath scripts reproducing all concrete finite-length bounds and small-field decoding examples in the paper.

## Repository Layout

```text
.
├── EllipticCodes.lean              # Root Lean library importing all 50 modules
├── EllipticCodes/                  # Formalization of Theorem 1.1 and finite-length certificates
├── PrintAxioms.lean                # Kernel axiom check across all public declarations
├── lakefile.toml                   # Lake package configuration
├── lake-manifest.json              # Pinned Mathlib dependency manifest (v4.36.0)
├── lean-toolchain                  # Pinned Lean 4 toolchain (v4.36.0)
└── scripts/
    ├── first_order_interpolation.py  # Taylor expansions and d = 1 interpolation over Weierstrass curves
    └── verify_theorems.py            # SageMath verification of Tables 1 & 2, decoding, DEEP, and RS bounds
```

## Building and Checking the Lean 4 Formalization

The formalization builds with **Lean 4.36.0** and **Mathlib v4.36.0** (pinned in `lean-toolchain` and `lake-manifest.json`). With [`elan`](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
```

To replay every compiled module through the standalone kernel checker `leanchecker` and inspect transitive axioms:

```sh
lake env sh -ec '
  for source in EllipticCodes/*.lean; do
    module=${source##*/}
    leanchecker "EllipticCodes.${module%.lean}"
  done
'
lake env lean PrintAxioms.lean
```

`#print axioms EllipticCodes.elliptic_capacity` reports only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the five finite-parameter theorems in `EllipticCodes.FiniteBounds` depend on zero axioms (`decide +kernel`).

## Paper-to-Lean Correspondence

All declarations below reside in the `EllipticCodes` namespace (with lattice estimates in `EllipticCodes.Lattice` and finite-table certificates in `EllipticCodes.FiniteBounds`).

| Paper reference | Key Lean declarations |
| --- | --- |
| **Theorem 1.1** (Uniform list-size and exact-support MCA bounds up to capacity on prescribed elliptic domains) | `elliptic_capacity`, `elliptic_capacity_list`, `elliptic_capacity_mca`, `elliptic_bounded_dimension` |
| **Section 2** (Short Weierstrass coordinate ring, pole-order normal form, dimension of $L(kO)$, zero bounds, erasure uniqueness) | `zeros_on_domain`, `unique_on_positions`, `elliptic_erasure_list`, `message_dimension`, `messageFunction_range` |
| **Section 2 & Lemma 2.1** (Nonvanishing Weierstrass derivation $D$, pole growth, divided Leibniz rule, truncated Taylor homomorphism, alternating Taylor identity) | `invariantDerivation`, `smooth_jet_bound`, `VectorField.iterated_poleBound`, `localJet`, `change_uniformizer`, `divided_leibniz`, `reverse_taylor_coefficient` |
| **Section 3 & Lemma 3.1** (Discrete simplex and weighted shell rank bound, factor-of-two interpolation surplus, scalar and primitive line differential equations) | `contact_target_card`, `Lattice.coordinate_sum`, `Lattice.good_fraction`, `Lattice.local_rank_bound`, `Lattice.elliptic_surplus`, `interpolation_kernel`, `primitive_coefficients`, `primitive_specializes`, `capacity_scalar_interpolation` |
| **Section 4, Lemma 4.1 & Proposition 4.2** (Invertible generic jet minor, separant degree descent, cleared implicit differentiation recurrence, coordinate residual supports) | `messageJet_leftInverse`, `invertible_jet_combination`, `generic_jet_minor`, `regular_stage`, `implicit_chain_rule`, `stage_chain`, `reconstructed_derivative`, `cleared_degree`, `recover_jet`, `residual_support`, `chartResidual_exact` |
| **Section 4 & Lemma 4.3** (Ronyai--Babai--Ganapathy zero-pattern bound, descending-cardinality prefix-product cover, exact list filtering) | `card_patterns_le_finrank`, `polynomial_pattern_bound`, `cover_contains_pattern`, `cover_size`, `Pruning.enumerate_complete`, `decodedList_exact` |
| **Section 5 & Proposition 5.2** (Quotient-space affine exception bound, simultaneous base-field witness lifting, high-extension-degree challenges) | `lifts_of_second_challenge`, `exists_exception_set`, `list_bound_of_charts`, `affine_bound_of_charts`, `generator_line_bound`, `independent_weights_lift`, `high_degree_weights` |
| **Section 6, Lemma 6.1, Proposition 6.2 & Tables 1–2** (Exact integer surplus, Singleton and alphabet-sensitive Johnson comparisons, list-size bounds, affine and degree-16 exception bounds) | `FiniteBounds.small_table`, `FiniteBounds.half_rate`, `FiniteBounds.quarter_rate`, `FiniteBounds.eighth_rate`, `FiniteBounds.sixteenth_rate` |

## Scope of the Formalization

`EllipticCodes/MainTheorem.lean` establishes both combinatorial assertions of Theorem 1.1 simultaneously in `EllipticCodes.elliptic_capacity`, quantifying the uniform exponent $c_\delta$ ahead of the finite field, short Weierstrass curve parameters, dimension $k$, agreement threshold $A$, prescribed nonsingular evaluation points, and received words. Curve functions are represented directly in Mathlib's `WeierstrassCurve.Affine.CoordinateRing` via `messageFunction_range` and evaluated at affine rational points via `pointEval`. Prefix-product pruning completeness and exact list filtering (parameterized by an erasure solver) are formalized in `EllipticCodes/Pruning.lean` and `EllipticCodes/Decoding.lean`, and the integer inequalities underlying Tables 1 and 2 are verified by kernel reduction in `EllipticCodes/FiniteBounds.lean`. Explicit asymptotic expressions for $c_\delta$, bit-operation runtime bounds, higher-genus extensions, and the two-round out-of-domain reduction are established in the paper.

## Running the SageMath Verification Scripts

With SageMath installed (tested with SageMath 10.7), run from the repository root:

```sh
sage -python scripts/verify_theorems.py
```

This script checks the exact integer counts in Tables 1 and 2, runs first-order interpolation and implicit jet reconstruction against exhaustive search over $\mathbb{F}_{59}$, verifies singular-stage descent at a $2$-torsion point and algebraic-closure zero-pattern covering, checks cyclic-subgroup divisor transfer over $\mathbb{F}_{17^4}$, and recomputes the two-round DEEP failure bounds and Reed--Solomon comparisons.
