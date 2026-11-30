/-
# Condition c from an entropy bound

`MEstimator.lean` and `MEstimatorArray.lean` take asymptotic equicontinuity of the
empirical process (van de Geer's condition c) as a hypothesis.  It is the only
assumption in the chain that is not a theorem somewhere.  This file supplies the
missing link: **an entropy bound on the shrinking class, plus consistency, gives
condition c.**

The entropy bound enters through `ModulusControlled`, which asks that the modulus
of continuity of the empirical process over the ball of radius `δ` be controlled,
uniformly in `n`, at a level `J δ` that can be made arbitrarily small by shrinking
`δ`.  That is exactly what symmetrization plus a Dudley entropy-integral bound
delivers after Markov's inequality: `lean-rademacher`'s

```
dudley_entropy_integral_abs :
    empiricalRademacherComplexity m F S ≤
      4 * ε + (12 / √m) * ∫ x in ε..(c/2), √(log (coveringNumber h' x))
```

bounds the complexity of a class `F` whose empirical norms are at most `c`; taking
`F` to be the shrinking class `{ψ_θ - ψ_θ₀ : |θ - θ₀| ≤ δ}` makes `c = c δ` tend to
zero with `δ`, and the `12/√m` cancels the `√n` scaling of the empirical process.
So `J δ` is their right-hand side, and `J δ` arbitrarily small for small `δ` is
the entropy condition.

Nothing here depends on their package: as elsewhere in this development the
adapter is written against the *shape* of the conclusion, so their theorem is
intended to discharge `ModulusControlled` (after Markov's inequality) once the
toolchains agree; that composition has not yet been checked.
-/
import TightnessRing.MEstimatorArray

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Stochastic

variable {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] {μ : ∀ n, Measure (α n)}

/-- `M δ n` bounds the oscillation of the empirical process over the ball of
radius `δ`, and that bound is controlled at level `J δ` uniformly in `n`.

This is a Dudley entropy-integral bound followed by Markov's inequality: if
`𝔼[M δ n] ≤ J δ` for all `n`, then `ℙ(M δ n > γ) ≤ J δ / γ`. -/
def ModulusControlled (μ : ∀ n, Measure (α n)) (M : ℝ → ∀ n, α n → ℝ) (J : ℝ → ℝ) :
    Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ γ : ℝ, 0 < γ → ∃ N : ℕ, ∀ n ≥ N,
    μ n {x | γ < M δ n x} ≤ ENNReal.ofReal (J δ / γ)

/-- The entropy condition: the modulus level can be made arbitrarily small by
shrinking the ball.  For a Dudley bound this is
`∫₀^{c δ} √(log N(x)) dx → 0` as `c δ → 0`. -/
def EntropyVanishing (J : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ J δ < ε

/-- **Condition c, derived.**  If the empirical process has a controlled modulus of
continuity whose level vanishes with the radius, and the estimator is consistent,
then the process is asymptotically equicontinuous along the estimator: the
difference is `o_P(1)`.

`Δ` is the estimation error `θ̂ₙ - θ₀` and `G` is the increment
`νₙ(ψ_θ̂ₙ) - νₙ(ψ_θ₀)` whose negligibility is condition c. -/
theorem isLittleOPA_of_modulusControlled
    {G Δ : ∀ n, α n → ℝ} {M : ℝ → ∀ n, α n → ℝ} {J : ℝ → ℝ}
    (hdom : ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) (x : α n), ‖Δ n x‖ ≤ δ → ‖G n x‖ ≤ M δ n x)
    (hM : ModulusControlled μ M J) (hJ : EntropyVanishing J)
    (hcons : IsLittleOPA μ Δ) :
    IsLittleOPA μ G := by
  intro γ hγ ε hε
  -- split the budget: half for the oscillation, half for leaving the ball
  obtain ⟨r, hr0, _, hrle⟩ := exists_real_le (ε / 2) (ENNReal.half_pos hε.ne')
  -- choose a radius small enough that the entropy level is below `r · γ`
  obtain ⟨δ, hδ0, hδJ⟩ := hJ (r * γ) (by positivity)
  have hJγ : ENNReal.ofReal (J δ / γ) ≤ ε / 2 :=
    le_trans (ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ hγ]; linarith)) hrle
  obtain ⟨N₁, h₁⟩ := hM δ hδ0 γ hγ
  obtain ⟨N₂, h₂⟩ := hcons δ hδ0 (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc μ n {x | γ < ‖G n x‖}
      ≤ μ n {x | γ < M δ n x} + μ n {x | δ < ‖Δ n x‖} := by
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
        exact absurd (le_trans (hdom δ hδ0 n x hcon.2) hcon.1) (not_le.mpr hx)
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (le_trans (h₁ n (le_of_max_le_left hn)) hJγ)
          (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

/-! ## The chain with no assumed equicontinuity

Feeding the previous theorem into `m_estimator_asymptotically_linear_array`
replaces condition c by an entropy bound on the shrinking class together with
consistency of the estimator.  Every hypothesis is then either a modelling
assumption (the estimating equation, differentiability of the population score),
an input that `isBigOP_empProc` supplies from Mathlib's CLT for i.i.d. L² scores,
or a finite-sample entropy
bound of the kind `lean-rademacher` proves. -/

/-- **Asymptotic linearity of an M-estimator, with condition c derived.** -/
theorem m_estimator_asymptotically_linear_of_entropy
    (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ : ∀ n, α n → ℝ) (θ₀ V : ℝ) (r : ∀ n, α n → ℝ)
    {M : ℝ → ∀ n, α n → ℝ} {J : ℝ → ℝ}
    (hV : V ≠ 0)
    (hscore : ∀ n x, empAvgAtA obs ψ θ n x = 0)
    (hθ₀ : popAvgP P (ψ θ₀) = 0)
    (hclt : IsBigOPA μ (empProcA obs P (ψ θ₀)))
    (hb : IsLittleOPA μ r)
    (hb' : ∀ n x, popAvgP P (ψ (θ n x)) - popAvgP P (ψ θ₀)
              = V * (θ n x - θ₀) + r n x * |θ n x - θ₀|)
    (hdom : ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) (x : α n), ‖θ n x - θ₀‖ ≤ δ →
        ‖empProcAtA obs P ψ θ n x - empProcA obs P (ψ θ₀) n x‖ ≤ M δ n x)
    (hM : ModulusControlled μ M J) (hJ : EntropyVanishing J)
    (hcons : IsLittleOPA μ (fun n x => θ n x - θ₀)) :
    IsLittleOPA μ (fun n x =>
      Real.sqrt n * (θ n x - θ₀) + V⁻¹ * empProcA obs P (ψ θ₀) n x) :=
  m_estimator_asymptotically_linear_array obs P ψ θ θ₀ V r hV hscore hθ₀ hclt hb hb'
    (isLittleOPA_of_modulusControlled hdom hM hJ hcons)

/-- The same, delivered in the influence-function format that the
semiparametric-efficiency developments consume. -/
theorem tendstoInProbArray_m_estimator_of_entropy
    (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ : ∀ n, α n → ℝ) (θ₀ V : ℝ) (r : ∀ n, α n → ℝ)
    {M : ℝ → ∀ n, α n → ℝ} {J : ℝ → ℝ}
    (hV : V ≠ 0)
    (hscore : ∀ n x, empAvgAtA obs ψ θ n x = 0)
    (hθ₀ : popAvgP P (ψ θ₀) = 0)
    (hclt : IsBigOPA μ (empProcA obs P (ψ θ₀)))
    (hb : IsLittleOPA μ r)
    (hb' : ∀ n x, popAvgP P (ψ (θ n x)) - popAvgP P (ψ θ₀)
              = V * (θ n x - θ₀) + r n x * |θ n x - θ₀|)
    (hdom : ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) (x : α n), ‖θ n x - θ₀‖ ≤ δ →
        ‖empProcAtA obs P ψ θ n x - empProcA obs P (ψ θ₀) n x‖ ≤ M δ n x)
    (hM : ModulusControlled μ M J) (hJ : EntropyVanishing J)
    (hcons : IsLittleOPA μ (fun n x => θ n x - θ₀)) :
    TendstoInProbArray μ (fun n x =>
      Real.sqrt n * (θ n x - θ₀)
        - (Real.sqrt n)⁻¹ * ∑ i : Fin n, (-(V⁻¹) * ψ θ₀ (obs n x i))) :=
  tendstoInProbArray_m_estimator obs P ψ θ θ₀ V r hV hscore hθ₀ hclt hb hb'
    (isLittleOPA_of_modulusControlled hdom hM hJ hcons)

end Stochastic
