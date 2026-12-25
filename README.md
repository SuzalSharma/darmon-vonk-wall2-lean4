# Explicit Cross-Prime Certificates and Defining Polynomials for Real Quadratic Ring Class Fields via Darmon–Vonk Rigid Meromorphic Cocycles

[![Lean 4 Wall 2 Verification](https://github.com/SuzalSharma/darmon-vonk-wall2-lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/SuzalSharma/darmon-vonk-wall2-lean4/actions/workflows/lean.yml)

A compact, human-readable **Lean 4** formalization certifying explicit cross-prime $p$-adic integrality/factorization laws and defining polynomials (quintics, septics, and a $D_4$ mirror quartic) for real quadratic ring class fields associated with Darmon–Vonk rigid meromorphic cocycles.

This repository accompanies the paper:

> **Suzal Sharma**, *Explicit Cross-Prime Certificates and Defining Polynomials for Real Quadratic Ring Class Fields via Darmon–Vonk Rigid Meromorphic Cocycles: A Lean 4 Formalization* (2026).

> **Scope note:** Although the root library name is `Bsd389a1`, the paper and the 8 highlighted Wall 2 modules focus strictly on **explicit real quadratic class field theory and Darmon–Vonk cocycle certificates** rather than the Birch and Swinnerton-Dyer conjecture.

## Toolchain & Verification Status

- **Lean 4:** `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Mathlib:** `v4.36.0` (pinned in `lakefile.toml` and `lake-manifest.json`)
- **Completeness:** Zero `sorry`, zero `admit`, and zero custom `axiom` declarations across `Bsd389a1/`. Verified via `lake env lean VerifyWall2.lean` (41 declaration reports from 38 `#print axioms` commands across the 8 Wall 2 modules): every theorem depends only on subsets of Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

## The 8 Verified Wall 2 Modules

| # | Module (`Bsd389a1.*`) | Discriminant / Prime(s) | Scope | Headline Theorems |
| :- | :--- | :--- | :--- | :--- |
| 1 | `DarmonVonkH473CrossPrimeP5` | $D = 473$, $p = 3, 5$ | Cross-prime 6-way isomorphism, exact leading-coefficient factorizations, and cubic discriminants | `sixway_H473_cross_prime_isomorphism`, `f5p_473_y5p_of_t_eq_zero`, `f5m_473_y5m_of_t_eq_zero`, `lc_f5p_473_factor`, `lc_f5m_473_factor`, `disc_f5p_473`, `disc_f5m_473` |
| 2 | `DarmonVonkH4757CrossPrimeP5` | $D = 4757$, $p = 3, 5$ | Cross-prime prime-independence for the cyclic quintic $D_5$ field $H_{4757}^+$ | `cross_prime_D5_H4757_isomorphism`, `f3p_4757_y3p_of_t_eq_zero`, `f5p_4757_y5p_of_t_eq_zero`, `lc_f3p_4757_factor`, `lc_f5p_4757_factor` |
| 3 | `DarmonVonkH817CrossPrimeP7` | $D = 817$, $p = 7$ (plus $H_{689}^+$ mirror quartic) | Cross-prime $p = 7$ quintic $J_7^+(5, 817)$ on $H_{817}^+$ and the $D_4$ mirror quartic $g_4^*(t)$ | `f7p_817_y7p_of_t_eq_zero`, `lc_f7p_817_factor`, `g4_mirror_irreducible_rat`, `g4_mirror_discriminant`, `g4_mirror_totally_real` |
| 4 | `DarmonVonkH11021CrossPrimeP7` | $D = 11021$, $p = 7$ | Degree-14 cyclic septic ($D_7$) cross-prime $p = 7$ singular modulus $J_7^+(5, 11021)$ | `f7p_11021_y7p_of_t_eq_zero`, `lc_f7p_11021_factor` |
| 5 | `DarmonVonkH817MonogenicQuintic` | $D = 817$, $p = 5$-only | Monogenic-unit quintic generator $X^5 + X^4 - 6X^3 - 5X^2 + 3X + 1$ for $H_{817}^+$ | `g5_817_root_isUnit`, `g5_817_irreducible_rat`, `g5_817_discriminant`, `g5_817_totally_real`, `g5_817_p5_only_witness` |
| 6 | `DarmonVonkH4348Septic` | $D = 4348$, $p = 5$-only | Cyclic septic ($D_7$) generator for $H_{4348}^+$ ($4 \cdot 1087$) | `g7_4348_irreducible_rat`, `g7_4348_discriminant`, `g7_4348_totally_real`, `g7_4348_p5_only_witness` |
| 7 | `DarmonVonkH1756P7OnlyQuintic` | $D = 1756$, $p = 7$-only | Cyclic quintic ($D_5$) generator and $U_7$ resolvent identity for $H_{1756}^+$ ($4 \cdot 439$) | `g5_1756_irreducible_rat`, `g5_1756_discriminant`, `g5_1756_totally_real`, `H1756_p7_only_and_lc_witness`, `F7p_1756_y7p_of_t_eq_zero` |
| 8 | `DarmonVonkH5176P7OnlySeptic` | $D = 5176$, $p = 7$-only | Cyclic septic ($D_7$) generator for $H_{5176}^+$ ($8 \cdot 647$) | `g7_5176_irreducible_rat`, `g7_5176_discriminant_value`, `g7_5176_totally_real`, `H5176_p7_only_and_gz_witness` |

### Direct Transitive Dependencies

The 8 Wall 2 modules import 4 additional base modules from `Bsd389a1/`:
- `Bsd389a1.DarmonVonkH473Isomorphism` (imported by `DarmonVonkH473CrossPrimeP5`)
- `Bsd389a1.DarmonVonkH4757Quintic` (imported by `DarmonVonkH4757CrossPrimeP5`)
- `Bsd389a1.DarmonVonkH689Quartic` (imported by `DarmonVonkH817CrossPrimeP7`)
- `Bsd389a1.DarmonVonkH11021Septic` (imported by `DarmonVonkH11021CrossPrimeP7`)

## Reproducing the Build (For Referees)

1. Install [elan](https://github.com/leanprover/elan) (the Lean toolchain manager). `elan` will automatically select `leanprover/lean4:v4.36.0` from `lean-toolchain`.
2. Build the 8 Wall 2 modules directly:

```bash
lake build \
  Bsd389a1.DarmonVonkH473CrossPrimeP5 \
  Bsd389a1.DarmonVonkH4757CrossPrimeP5 \
  Bsd389a1.DarmonVonkH817CrossPrimeP7 \
  Bsd389a1.DarmonVonkH11021CrossPrimeP7 \
  Bsd389a1.DarmonVonkH817MonogenicQuintic \
  Bsd389a1.DarmonVonkH4348Septic \
  Bsd389a1.DarmonVonkH1756P7OnlyQuintic \
  Bsd389a1.DarmonVonkH5176P7OnlySeptic
```

3. Or build the entire `Bsd389a1` library:

```bash
lake build
```

4. Run the kernel axiom audit across the 8 Wall 2 modules (and optionally scan `Bsd389a1/`):

```bash
lake env lean VerifyWall2.lean
grep -rnE '\b(sorry|admit|axiom)\b' Bsd389a1/
```

## License & Citation

This software is released under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for structured citation metadata. The `v1.0.0` release is hosted at [github.com/SuzalSharma/darmon-vonk-wall2-lean4](https://github.com/SuzalSharma/darmon-vonk-wall2-lean4) (tag [`v1.0.0`](https://github.com/SuzalSharma/darmon-vonk-wall2-lean4/releases/tag/v1.0.0)) and archived on Zenodo with DOI [`10.5281/zenodo.25626872`](https://doi.org/10.5281/zenodo.25626872) (record [`25626872`](https://zenodo.org/records/25626872)).
