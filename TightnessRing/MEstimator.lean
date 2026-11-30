/-
# Asymptotic linearity of M-estimators, proved as ring algebra

An application of `OpRing.lean`: the scalar case of

* S. van de Geer, *Empirical Process Theory* (2022), Lemma 10.2.1, and
* the M-estimator section of *The ring of uniform tightness*.

The point of the exercise is that once `O_P(1)` is a ring `A` and `o_P(1)` is an
ideal `I ⊆ A`, the classical proof

    0 = Pₙψ_θ̂ = (Pₙ - P)ψ_θ̂ + Pψ_θ̂,   Pψ_θ̂ = V(θ̂-θ₀) + o(|θ̂-θ₀|)
    ⟹  √n(θ̂ - θ₀) = -V⁻¹ √n Pₙψ_θ₀ + o_P(1)

becomes *bookkeeping in `A` together with two uses of the absorption law
`A · I ⊆ I`* — which is exactly the step that handles the remainder term.

Nothing here is assumed about the `√n`-rate of `θ̂`: it is **derived**
(`isBigOP_of_mul_add_littleOP`, then `hroot` inside the main proof).
-/
import TightnessRing.OpRing
import Mathlib.Probability.CentralLimitTheorem

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal Function

namespace Stochastic

variable {Ω : Type*} [MeasureSpace Ω]

/-! ## Empirical measure, population measure, empirical process

Observations `Z 0, Z 1, …` are real valued; `ψ θ z` is the score at parameter `θ`
and observation `z`.  We write `Pₙ g` for `empAvg`, `P g` for `popAvg` and
`νₙ(g) = √n (Pₙ - P) g` for `empProc`. -/

/-- The empirical measure applied to `g`:  `Pₙ g = n⁻¹ ∑_{i<n} g(Zᵢ)`. -/
noncomputable def empAvg (Z : ℕ → Ω → ℝ) (g : ℝ → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => (∑ i ∈ range n, g (Z i ω)) / n

/-- The population mean  `P g = 𝔼 g(Z₀)`. -/
noncomputable def popAvg (Z : ℕ → Ω → ℝ) (g : ℝ → ℝ) : ℝ := ℙ[fun ω => g (Z 0 ω)]

/-- `Pₙ ψ_θ̂ₙ`: the empirical measure applied to the score at the *estimated*
parameter.  Note `θ̂ₙ` is itself random, so this is not `empAvg` of a fixed `g`. -/
noncomputable def empAvgAt (Z : ℕ → Ω → ℝ) (ψ : ℝ → ℝ → ℝ) (θ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => (∑ i ∈ range n, ψ (θ n ω) (Z i ω)) / n

/-- The empirical process `νₙ(g) = √n (Pₙ - P) g`. -/
noncomputable def empProc (Z : ℕ → Ω → ℝ) (g : ℝ → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => Real.sqrt n * (empAvg Z g n ω - popAvg Z g)

/-- The empirical process at the estimated parameter, `νₙ(ψ_θ̂ₙ)`. -/
noncomputable def empProcAt (Z : ℕ → Ω → ℝ) (ψ : ℝ → ℝ → ℝ) (θ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => Real.sqrt n * (empAvgAt Z ψ θ n ω - popAvg Z (ψ (θ n ω)))

/-! ## Deriving a rate from an approximate factorisation

The one genuinely analytic ingredient beyond the ring laws.  If `Y = X·(V + u)`
with `V ≠ 0` and `u ∈ o_P(1)`, then `X` inherits the tightness of `Y`: on the
event `|u| ≤ |V|/2` the factor `V + u` is bounded away from `0`. -/

/-- If `Y = X · (V + u)` with `V ≠ 0`, `Y ∈ O_P(1)` and `u ∈ o_P(1)`, then
`X ∈ O_P(1)`.  Applied with `Y = √n Pψ_θ̂` and `X = √n(θ̂-θ₀)` this *derives*
`√n`-consistency of the M-estimator. -/
theorem isBigOP_of_mul_add_littleOP {X Y u : ℕ → Ω → ℝ} {V : ℝ} (hV : V ≠ 0)
    (hY : IsBigOP Y) (hu : IsLittleOP u) (hfac : ∀ n ω, Y n ω = X n ω * (V + u n ω)) :
    IsBigOP X := by
  have hVpos : 0 < |V| := abs_pos.mpr hV
  intro ε hε
  obtain ⟨M, hM, N₁, h₁⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N₂, h₂⟩ := hu (|V| / 2) (by positivity) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨2 * M / |V|, by positivity, max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | 2 * M / |V| < ‖X n ω‖}
      ≤ ℙ {ω | M < ‖Y n ω‖} + ℙ {ω | |V| / 2 < ‖u n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hy hu' => ?_)
        rw [Real.norm_eq_abs] at hy hu' ⊢
        -- `V + u` cannot be small when `u` is small
        have htri : |V| ≤ |V + u n ω| + |u n ω| := by
          have h := abs_add_le (V + u n ω) (-u n ω)
          simpa using h
        have hlow : |V| / 2 ≤ |V + u n ω| := by linarith
        have hfac' : |X n ω| * |V + u n ω| = |Y n ω| := by
          rw [hfac n ω, abs_mul]
        have hmul : |X n ω| * (|V| / 2) ≤ |Y n ω| := by
          rw [← hfac']
          exact mul_le_mul_of_nonneg_left hlow (abs_nonneg _)
        rw [le_div_iff₀ hVpos]
        linarith
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

/-! ## Asymptotic linearity -/

/-- **Asymptotic linearity of an M-estimator** (van de Geer, Lemma 10.2.1, scalar
case).  Let `θ̂ₙ` solve the estimating equation `Pₙ ψ_θ̂ₙ = 0` and let `θ₀` solve
`P ψ_θ₀ = 0`.  Assume

* `hclt`  : the empirical process `νₙ(ψ_θ₀) = √n Pₙψ_θ₀` is `O_P(1)`
            (the CLT input; supplied for i.i.d. L² scores by `isBigOP_empProc` below);
* `hb`,`hb'` : *condition b*, differentiability of `θ ↦ Pψ_θ` at `θ₀` with
            derivative `V ≠ 0`, evaluated along `θ̂ₙ`: the remainder `r` is
            `o_P(1)` (this is where consistency of `θ̂ₙ` enters);
* `hc`    : *condition c*, asymptotic equicontinuity of the empirical process,
            `νₙ(ψ_θ̂ₙ) - νₙ(ψ_θ₀) ∈ o_P(1)`.

Then `θ̂ₙ` is asymptotically linear with influence function `-V⁻¹ψ_θ₀`:

  `√n (θ̂ₙ - θ₀) + V⁻¹ νₙ(ψ_θ₀) ∈ o_P(1)`.

Combined with a CLT for `νₙ(ψ_θ₀)` this is `√n(θ̂ₙ-θ₀) ⇝ N(0, V⁻¹JV⁻¹)`. -/
theorem m_estimator_asymptotically_linear
    (Z : ℕ → Ω → ℝ) (ψ : ℝ → ℝ → ℝ) (θ : ℕ → Ω → ℝ) (θ₀ V : ℝ) (r : ℕ → Ω → ℝ)
    (hV : V ≠ 0)
    (hscore : ∀ n ω, empAvgAt Z ψ θ n ω = 0)
    (hθ₀ : popAvg Z (ψ θ₀) = 0)
    (hclt : IsBigOP (empProc Z (ψ θ₀)))
    (hb : IsLittleOP r)
    (hb' : ∀ n ω, popAvg Z (ψ (θ n ω)) - popAvg Z (ψ θ₀)
              = V * (θ n ω - θ₀) + r n ω * |θ n ω - θ₀|)
    (hc : IsLittleOP (fun n ω => empProcAt Z ψ θ n ω - empProc Z (ψ θ₀) n ω)) :
    IsLittleOP (fun n ω =>
      Real.sqrt n * (θ n ω - θ₀) + V⁻¹ * empProc Z (ψ θ₀) n ω) := by
  -- the sign of the estimation error, so that `|θ̂-θ₀| = σ·(θ̂-θ₀)`
  have hσ : IsBigOP (fun n ω => if 0 ≤ θ n ω - θ₀ then (1 : ℝ) else -1) :=
    isBigOP_of_bounded (C := 1) (fun n ω => by split <;> simp)
  -- `u = r·σ` is still `o_P(1)`: the ideal absorbs the bounded factor
  have hu : IsLittleOP
      (fun n ω => r n ω * (if 0 ≤ θ n ω - θ₀ then (1 : ℝ) else -1)) :=
    (IsLittleOP.mul_bigOP hb hσ).congr (fun _ _ => rfl)
  -- Condition b, rewritten as an exact factorisation of `√n Pψ_θ̂`
  have hfac : ∀ (n : ℕ) (ω : Ω), Real.sqrt n * popAvg Z (ψ (θ n ω))
      = (Real.sqrt n * (θ n ω - θ₀)) *
          (V + r n ω * (if 0 ≤ θ n ω - θ₀ then (1 : ℝ) else -1)) := by
    intro n ω
    have h := hb' n ω
    rw [hθ₀, sub_zero] at h
    rw [h]
    split
    · rename_i hpos
      rw [abs_of_nonneg hpos]; ring
    · rename_i hneg
      rw [abs_of_neg (not_le.mp hneg)]; ring
  -- The estimating equation plus condition c:  `√n Pψ_θ̂ + νₙ(ψ_θ₀) ∈ I`
  have hSG : IsLittleOP (fun n ω =>
      Real.sqrt n * popAvg Z (ψ (θ n ω)) + empProc Z (ψ θ₀) n ω) := by
    refine (IsLittleOP.neg hc).congr (fun n ω => ?_)
    simp only [Pi.neg_apply, empProcAt, hscore n ω, zero_sub, mul_neg]
    ring
  -- hence `√n Pψ_θ̂ ∈ A`
  have hS : IsBigOP (fun n ω => Real.sqrt n * popAvg Z (ψ (θ n ω))) :=
    (hSG.isBigOP.sub hclt).congr (fun n ω => by simp only [Pi.sub_apply]; ring)
  -- **`√n`-consistency, derived** rather than assumed
  have hroot : IsBigOP (fun n ω => Real.sqrt n * (θ n ω - θ₀)) :=
    isBigOP_of_mul_add_littleOP hV hS hu hfac
  -- **the ideal step**: `O_P(1) · o_P(1) = o_P(1)` kills the remainder
  have hcross : IsLittleOP (fun n ω =>
      (Real.sqrt n * (θ n ω - θ₀)) *
        (r n ω * (if 0 ≤ θ n ω - θ₀ then (1 : ℝ) else -1))) :=
    (IsLittleOP.bigOP_mul hroot hu).congr (fun _ _ => rfl)
  -- subtract it off: `V·√n(θ̂-θ₀) + νₙ(ψ_θ₀) ∈ I`
  have hmain : IsLittleOP (fun n ω =>
      V * (Real.sqrt n * (θ n ω - θ₀)) + empProc Z (ψ θ₀) n ω) := by
    refine (hSG.sub hcross).congr (fun n ω => ?_)
    simp only [Pi.sub_apply]
    rw [hfac n ω]
    ring
  -- finally divide by `V`
  refine (hmain.const_mul V⁻¹).congr (fun n ω => ?_)
  field_simp

/-! ## The CLT hypothesis, discharged

Mathlib's central limit theorem combined with `IsBigOP.of_tendstoInDistribution`
shows that the empirical process at a fixed square-integrable `g` is `O_P(1)`.
So `hclt` in `m_estimator_asymptotically_linear` is a *theorem*, not an axiom. -/

section CLT

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

/-- **The empirical process is `O_P(1)`**, straight from Mathlib's CLT. -/
theorem isBigOP_empProc (Z : ℕ → Ω → ℝ) (g : ℝ → ℝ)
    (hL2 : MemLp (fun ω => g (Z 0 ω)) 2 ℙ)
    (hindep : iIndepFun (fun i ω => g (Z i ω)) ℙ)
    (hident : ∀ i, IdentDistrib (fun ω => g (Z i ω)) (fun ω => g (Z 0 ω)) ℙ ℙ) :
    IsBigOP (empProc Z g) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω => g (Z i ω))
    (Y := (id : ℝ → ℝ)) HasLaw.id hL2 hindep hident
  refine (IsBigOP.of_tendstoInDistribution hclt).congr (fun n ω => ?_)
  simp only [empProc, empAvg, popAvg]
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · simp [hn0]
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    field_simp
    linear_combination (∑ k ∈ range n, g (Z k ω) - (n : ℝ) * ℙ[fun ω => g (Z 0 ω)]) * hsq

end CLT

/-! ## The hypotheses are not vacuous: the sample mean

Squared-error loss `γ_θ(z) = (z-θ)²/2` has score `ψ_θ(z) = θ - z`, and the
resulting M-estimator is the sample mean.  The score equation, condition b in
its probabilistic form and the consequence of condition c used here all hold
(with `V = 1`, remainder `r = 0`, and an *exactly* zero equicontinuity defect);
the CLT input `hclt` is left as a hypothesis, supplied by `isBigOP_empProc` for
i.i.d. L² data. -/

section SampleMean

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

omit [MeasureSpace Ω] in
private lemma sum_const_sub (Z : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range n, (c - Z i ω) = n * c - ∑ i ∈ range n, Z i ω := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [MeasureSpace Ω] in
/-- The sample mean solves the score equation `Pₙ ψ_θ̂ = 0` exactly, for every `n`. -/
lemma empAvgAt_sample_mean (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empAvgAt Z (fun θ z => θ - z) (empAvg Z id) n ω = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [empAvgAt, h]
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
    simp only [empAvgAt, empAvg, id_eq]
    rw [sum_const_sub]
    field_simp
    ring

/-- `P(c - Z) = c - PZ`. -/
lemma popAvg_const_sub (Z : ℕ → Ω → ℝ) (hint : Integrable (Z 0) ℙ) (c : ℝ) :
    popAvg Z (fun z => c - z) = c - popAvg Z id := by
  simp only [popAvg, id_eq]
  rw [integral_sub (integrable_const c) hint, integral_const]
  simp

/-- **Non-vacuity check.**  For the sample mean every hypothesis of
`m_estimator_asymptotically_linear` holds — apart from the central limit theorem
`hclt`, which no set of algebraic axioms can supply — and the theorem returns the
(here trivially true) asymptotic linearity statement. -/
theorem sample_mean_asymptotically_linear (Z : ℕ → Ω → ℝ) (hint : Integrable (Z 0) ℙ)
    (hclt : IsBigOP (empProc Z (fun z => popAvg Z id - z))) :
    IsLittleOP (fun n ω => Real.sqrt n * (empAvg Z id n ω - popAvg Z id)
      + (1 : ℝ)⁻¹ * empProc Z (fun z => popAvg Z id - z) n ω) := by
  have hpop : ∀ c : ℝ, popAvg Z (fun z => c - z) = c - popAvg Z id :=
    popAvg_const_sub Z hint
  refine m_estimator_asymptotically_linear Z (fun θ z => θ - z) (empAvg Z id)
    (popAvg Z id) 1 0 one_ne_zero (empAvgAt_sample_mean Z) ?_ hclt IsLittleOP.zero ?_ ?_
  · rw [hpop]; ring
  · intro n ω; rw [hpop, hpop]; simp
  · refine IsLittleOP.zero.congr (fun n ω => ?_)
    simp only [Pi.zero_apply, empProcAt, empProc, empAvgAt_sample_mean Z n ω, hpop]
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
      simp only [empAvg, id_eq]
      rw [sum_const_sub]
      field_simp
      ring

end SampleMean

end Stochastic
