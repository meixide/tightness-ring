# CLAUDE.md — project guide

Lean 4 formalisation of the stochastic order symbols of asymptotic statistics:
`O_P(1)` is a commutative ring, `o_P(1)` is an ideal of it, and "`= … + o_P(1)`"
is an equality in the quotient. Applied to derive asymptotic linearity of
M-estimators (van de Geer's lecture notes, Lemma 10.2.1), including the
`√n`-rate that the proof there uses without deriving.

Machine-local, non-public session context (if present) lives in
`private/CONTEXT.md`, which is gitignored. Read it first when resuming work.

## Build and verify

```bash
lake exe cache get   # REQUIRED on fresh clones; fetches prebuilt Mathlib (~10 GB free needed)
lake build           # the library itself builds in under a minute after that
```

Verification invariants — keep these true in every commit:

- Zero `sorry`: `grep -rn "sorry" TightnessRing*.lean TightnessRing/` must be empty.
- Axioms: `#print axioms <thm>` must report only `propext`, `Classical.choice`,
  `Quot.sound` for every public declaration. `python3 scripts/check_axioms.py`
  (after `lake build`) does this for all of them and runs in CI; it also catches
  `sorry` (as `sorryAx`), which `lake build` only warns about.
- CI (`.github/workflows/ci.yml`) uses `leanprover/lean-action` with
  `use-mathlib-cache: true`; if it breaks it is almost always the pinned Mathlib
  revision aging out of the cache — bump `lake-manifest.json` and fix drift.

Toolchain: Lean v4.34.0-rc1 (`lean-toolchain`), Mathlib pinned in
`lake-manifest.json`.

## Module map

| module | contents | headline declarations |
|---|---|---|
| `TightnessRing/OpRing.lean` | the ring, the ideal, the quotient; tightness grounding | `IsBigOP`, `IsLittleOP`, `meas_lt_norm_le_add`, `OP1`, `oP1`, `asympEq_iff_quotient_eq`, `oP1_not_isPrime`, `IsBigOP.of_tendstoInDistribution` (Prokhorov), `isLittleOP_average_sub_expectation` (LLN) |
| `TightnessRing/MEstimator.lean` | fixed-space M-estimator theorem | `isBigOP_of_mul_add_littleOP` (rate derivation), `m_estimator_asymptotically_linear`, `isBigOP_empProc` (CLT discharge), `sample_mean_asymptotically_linear` (non-vacuity) |
| `TightnessRing/Rates.lean` | finite-sample bounds as ideal membership | `HasRate`, `HasRate.add/.mul/.isLittleOP`, `excessRisk_hasRate` (ERM), `isLittleOP_sqrt_mul_of_product_rate` (double ML) |
| `TightnessRing/Interop.lean` | the same structure on triangular arrays `μ : ∀ n, Measure (α n)` | `IsBigOPA`, `IsLittleOPA`, `OP1A`, `oP1A`, `isBigOPA_const_space_iff`, `TendstoInProbArray`, `tendstoInProbArray_iff_isLittleOPA`, `HasRateA.of_tailBound` |
| `TightnessRing/MEstimatorArray.lean` | the M-estimator theorem on arrays | `m_estimator_asymptotically_linear_array`, `tendstoInProbArray_m_estimator` (influence-function format) |
| `TightnessRing/Equicontinuity.lean` | condition c derived from an entropy bound | `ModulusControlled`, `EntropyVanishing`, `isLittleOPA_of_modulusControlled`, `*_of_entropy` capstones |

Browsable overview: `docs/index.html`, deployed at
<https://meixide.github.io/tightness-ring/> (GitHub Pages, branch `main`, `/docs`).

## Design decisions (the ones to defend, with reasons)

1. **`Subring`/`Ideal` over the Pi ring, never hand-rolled instances.**
   `ℕ → Ω → ℝ` is already a `CommRing` via Pi instances; all eight ring axioms are
   inherited and only *closure* needs proof — which is exactly the four calculus
   rules. A prior attempt that hand-rolled `AddMonoid`/`Ring` instances stalled
   with ~16 sorries.
2. **`smul_mem'` of `oP1` *is* absorption.** `Ideal` over a commutative ring asks
   for closure under scalar multiplication by ring elements; the scalars here are
   `O_P(1)` sequences, so the field is discharged by `IsLittleOP.bigOP_mul`,
   i.e. `O_P(1)·o_P(1) = o_P(1)`.
3. **No measurability hypotheses in the ring or the M-estimator theorem.** Mathlib measures are outer measures
   defined on every set; `measure_mono` and `measure_union_le` hold
   unconditionally, and every closure proof routes through the single union-bound
   lemma `meas_lt_norm_le_add`. Law-based statements (`isBigOP_iff_map`,
   `isBigOP_of_isTightMeasureSet`) do need `AEMeasurable` — which is why the
   elementary ε–M–N form is the primitive.
4. **`isBigOP_of_mul_add_littleOP` uses a set inclusion, not division.**
   `V + u_n` can vanish with small positive probability; on `{|u_n| ≤ |V|/2}` it
   is bounded away from zero, giving
   `{|X_n| > 2M/|V|} ⊆ {|Y_n| > M} ∪ {|u_n| > |V|/2}`.
5. **The `∃ N` in `IsBigOP` is a convenience, not a necessity.** Tightness of
   the whole family (`∀ n`) is also closed under products by the same union bound,
   and for real random variables finitely many indices never matter, so the two
   notions agree. The `∃ N` form matches how the symbol is used (eventually, i.e.
   along `atTop`) and keeps the notion separate from Mathlib's
   `IsTightMeasureSet`, to which it is bridged, not identified. (Corrected
   2026-11-30: an earlier version called it load-bearing; the audit showed that
   is false.)

## Style

British spelling in code comments and README ("formalisation"); the Statistical
Science manuscript (kept outside this repo) is American. Proof style: `calc`
chains through `meas_lt_norm_le_add`; keep the ε/2-splitting idiom of the
existing closure proofs.

## Relation to other Lean developments (and the version-skew table)

| project | Lean pin | role |
|---|---|---|
| this repo | v4.34.0-rc1 | asymptotic layer |
| `auto-res/lean-rademacher` (MIT) | v4.27.0-rc1 | finite-sample; its `dudley_entropy_integral_abs` is the intended discharge of `ModulusControlled` |
| `junwei-lu/Lean-Asymptotic-Statistical-Theory` | v4.29.1 | assumes asymptotic linearity (`asympLinear_25_54`); `tendstoInProbArray_m_estimator` proves that predicate |

Downgrading this repo to lean-rademacher's pin loses Mathlib's
`Probability/CentralLimitTheorem.lean` (absent at that revision) and with it
`isBigOP_empProc`. Prefer bumping *their* side.

## Open problems, in order

1. Discharge `ModulusControlled` from `dudley_entropy_integral_abs`
   (blocked on version skew only).
2. Vector parameters: `ℝᵖ`-valued sequences as a module over the scalar ring,
   keeping the scalar case intact.
3. Mathlib-conformant naming and filter-generality, before proposing anything
   upstream. `IsBigOP`/`IsLittleOP` are not Mathlib-style names.

## Provenance rule

The README states the code was AI-assisted and that the author checked the
definitions and the statements of the reported results (not the proofs, which
the kernel certifies). Any new or changed definition or statement added by an AI
session must be flagged to the author for that check before it is pushed — that
public sentence must stay true.
