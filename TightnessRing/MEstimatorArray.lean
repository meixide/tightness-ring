/-
# M-estimators on a triangular array

The array port of `MEstimator.lean`.  The mathematics is unchanged — this is the
same proof of van de Geer's Lemma 10.2.1 — but it now runs in the setting the
other Lean developments actually use: the size-`n` sample lives in `α n` carrying
a measure `μ n`, and `obs n x i` is the `i`-th observation of that sample.

Taking `α n = Fin n → Ω` and `μ n = Measure.pi (fun _ => P)` gives exactly the
setting of `Lean-Asymptotic-Statistical-Theory`, and the final theorem
`tendstoInProbArray_m_estimator` delivers the asymptotic-linearity predicate
those developments take as an assumption, with influence function `-V⁻¹ψ_θ₀`
written in their own format.
-/
import TightnessRing.Interop

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Stochastic

variable {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] {μ : ∀ n, Measure (α n)}

/-! ## Empirical and population averages on an array -/

/-- `Pₙ g` for the size-`n` sample: `obs n x i` is the `i`-th observation. -/
noncomputable def empAvgA (obs : ∀ n, α n → Fin n → ℝ) (g : ℝ → ℝ) : ∀ n, α n → ℝ :=
  fun n x => (∑ i : Fin n, g (obs n x i)) / n

/-- `P g = ∫ g dP` against the population law of a single observation. -/
noncomputable def popAvgP (P : Measure ℝ) (g : ℝ → ℝ) : ℝ := ∫ z, g z ∂P

/-- `Pₙ ψ_θ̂ₙ`, the empirical measure at the estimated parameter. -/
noncomputable def empAvgAtA (obs : ∀ n, α n → Fin n → ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ : ∀ n, α n → ℝ) : ∀ n, α n → ℝ :=
  fun n x => (∑ i : Fin n, ψ (θ n x) (obs n x i)) / n

/-- The empirical process `νₙ(g) = √n (Pₙ - P) g`. -/
noncomputable def empProcA (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ) (g : ℝ → ℝ) :
    ∀ n, α n → ℝ :=
  fun n x => Real.sqrt n * (empAvgA obs g n x - popAvgP P g)

/-- The empirical process at the estimated parameter. -/
noncomputable def empProcAtA (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ : ∀ n, α n → ℝ) : ∀ n, α n → ℝ :=
  fun n x => Real.sqrt n * (empAvgAtA obs ψ θ n x - popAvgP P (ψ (θ n x)))

/-! ## Deriving the rate -/

/-- If `Y = X · (V + u)` with `V ≠ 0`, `Y ∈ O_P(1)` and `u ∈ o_P(1)`, then `X ∈ O_P(1)`. -/
theorem isBigOPA_of_mul_add_littleOPA {X Y u : ∀ n, α n → ℝ} {V : ℝ} (hV : V ≠ 0)
    (hY : IsBigOPA μ Y) (hu : IsLittleOPA μ u)
    (hfac : ∀ n x, Y n x = X n x * (V + u n x)) : IsBigOPA μ X := by
  have hVpos : 0 < |V| := abs_pos.mpr hV
  intro ε hε
  obtain ⟨M, hM, N₁, h₁⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N₂, h₂⟩ := hu (|V| / 2) (by positivity) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨2 * M / |V|, by positivity, max N₁ N₂, fun n hn => ?_⟩
  calc μ n {x | 2 * M / |V| < ‖X n x‖}
      ≤ μ n {x | M < ‖Y n x‖} + μ n {x | |V| / 2 < ‖u n x‖} := by
        refine measA_lt_norm_le_add (fun x hy hu' => ?_)
        rw [Real.norm_eq_abs] at hy hu' ⊢
        have htri : |V| ≤ |V + u n x| + |u n x| := by
          have h := abs_add_le (V + u n x) (-u n x)
          simpa using h
        have hlow : |V| / 2 ≤ |V + u n x| := by linarith
        have hfac' : |X n x| * |V + u n x| = |Y n x| := by rw [hfac n x, abs_mul]
        have hmul : |X n x| * (|V| / 2) ≤ |Y n x| := by
          rw [← hfac']
          exact mul_le_mul_of_nonneg_left hlow (abs_nonneg _)
        rw [le_div_iff₀ hVpos]
        linarith
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

/-! ## Asymptotic linearity, on the array -/

/-- **van de Geer Lemma 10.2.1 on a triangular array.**  Same statement and same
proof as the fixed-space version; `√n`-consistency is still derived rather than
assumed. -/
theorem m_estimator_asymptotically_linear_array
    (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ : ∀ n, α n → ℝ) (θ₀ V : ℝ) (r : ∀ n, α n → ℝ)
    (hV : V ≠ 0)
    (hscore : ∀ n x, empAvgAtA obs ψ θ n x = 0)
    (hθ₀ : popAvgP P (ψ θ₀) = 0)
    (hclt : IsBigOPA μ (empProcA obs P (ψ θ₀)))
    (hb : IsLittleOPA μ r)
    (hb' : ∀ n x, popAvgP P (ψ (θ n x)) - popAvgP P (ψ θ₀)
              = V * (θ n x - θ₀) + r n x * |θ n x - θ₀|)
    (hc : IsLittleOPA μ (fun n x => empProcAtA obs P ψ θ n x - empProcA obs P (ψ θ₀) n x)) :
    IsLittleOPA μ (fun n x =>
      Real.sqrt n * (θ n x - θ₀) + V⁻¹ * empProcA obs P (ψ θ₀) n x) := by
  have hσ : IsBigOPA μ (fun n x => if 0 ≤ θ n x - θ₀ then (1 : ℝ) else -1) :=
    isBigOPA_of_bounded (C := 1) (fun n x => by split <;> simp)
  have hu : IsLittleOPA μ
      (fun n x => r n x * (if 0 ≤ θ n x - θ₀ then (1 : ℝ) else -1)) :=
    IsLittleOPA.congr (IsLittleOPA.mul_bigOPA hb hσ) (fun _ _ => rfl)
  have hfac : ∀ (n : ℕ) (x : α n), Real.sqrt n * popAvgP P (ψ (θ n x))
      = (Real.sqrt n * (θ n x - θ₀)) *
          (V + r n x * (if 0 ≤ θ n x - θ₀ then (1 : ℝ) else -1)) := by
    intro n x
    have h := hb' n x
    rw [hθ₀, sub_zero] at h
    rw [h]
    split
    · rename_i hpos
      rw [abs_of_nonneg hpos]; ring
    · rename_i hneg
      rw [abs_of_neg (not_le.mp hneg)]; ring
  have hSG : IsLittleOPA μ (fun n x =>
      Real.sqrt n * popAvgP P (ψ (θ n x)) + empProcA obs P (ψ θ₀) n x) := by
    refine IsLittleOPA.congr (IsLittleOPA.neg hc) (fun n x => ?_)
    simp only [Pi.neg_apply, empProcAtA, hscore n x, zero_sub, mul_neg]
    ring
  have hS : IsBigOPA μ (fun n x => Real.sqrt n * popAvgP P (ψ (θ n x))) :=
    IsBigOPA.congr (IsBigOPA.sub (IsLittleOPA.isBigOPA hSG) hclt)
      (fun n x => by simp only [Pi.sub_apply]; ring)
  have hroot : IsBigOPA μ (fun n x => Real.sqrt n * (θ n x - θ₀)) :=
    isBigOPA_of_mul_add_littleOPA hV hS hu hfac
  have hcross : IsLittleOPA μ (fun n x =>
      (Real.sqrt n * (θ n x - θ₀)) *
        (r n x * (if 0 ≤ θ n x - θ₀ then (1 : ℝ) else -1))) :=
    IsLittleOPA.congr (IsLittleOPA.bigOPA_mul hroot hu) (fun _ _ => rfl)
  have hmain : IsLittleOPA μ (fun n x =>
      V * (Real.sqrt n * (θ n x - θ₀)) + empProcA obs P (ψ θ₀) n x) := by
    refine IsLittleOPA.congr (IsLittleOPA.sub hSG hcross) (fun n x => ?_)
    simp only [Pi.sub_apply]
    rw [hfac n x]
    ring
  refine IsLittleOPA.congr (IsLittleOPA.const_mul V⁻¹ hmain) (fun n x => ?_)
  field_simp

/-! ## The handoff

Rewriting the conclusion in the influence-function format used by
`Lean-Asymptotic-Statistical-Theory`: the residual is
`√n (θ̂ₙ - θ₀) - (√n)⁻¹ ∑ᵢ φ(Xᵢ)` with `φ = -V⁻¹ψ_θ₀`. -/

omit [∀ n, MeasurableSpace (α n)] in
/-- The conclusion above, rewritten as a linearisation residual. -/
theorem empProc_eq_influence_sum (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ)
    (ψ : ℝ → ℝ → ℝ) (θ₀ V : ℝ) (hθ₀ : popAvgP P (ψ θ₀) = 0) (n : ℕ) (x : α n) :
    V⁻¹ * empProcA obs P (ψ θ₀) n x
      = -((Real.sqrt n)⁻¹ * ∑ i : Fin n, (-(V⁻¹) * ψ θ₀ (obs n x i))) := by
  simp only [empProcA, empAvgA, hθ₀, sub_zero, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    field_simp
    linear_combination (V⁻¹ * ∑ i : Fin n, ψ θ₀ (obs n x i)) * hsq

/-- **The complete chain.**  Conditions b and c (in probabilistic form) on a
triangular array produce the asymptotic-linearity predicate that the
semiparametric-efficiency developments assume, as restated in `Interop.lean`,
with influence function `-V⁻¹ψ_θ₀`.  Once their library can be imported, this
discharges their hypothesis without modifying their side. -/
theorem tendstoInProbArray_m_estimator
    (obs : ∀ n, α n → Fin n → ℝ) (P : Measure ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ : ∀ n, α n → ℝ) (θ₀ V : ℝ) (r : ∀ n, α n → ℝ)
    (hV : V ≠ 0)
    (hscore : ∀ n x, empAvgAtA obs ψ θ n x = 0)
    (hθ₀ : popAvgP P (ψ θ₀) = 0)
    (hclt : IsBigOPA μ (empProcA obs P (ψ θ₀)))
    (hb : IsLittleOPA μ r)
    (hb' : ∀ n x, popAvgP P (ψ (θ n x)) - popAvgP P (ψ θ₀)
              = V * (θ n x - θ₀) + r n x * |θ n x - θ₀|)
    (hc : IsLittleOPA μ (fun n x => empProcAtA obs P ψ θ n x - empProcA obs P (ψ θ₀) n x)) :
    TendstoInProbArray μ (fun n x =>
      Real.sqrt n * (θ n x - θ₀)
        - (Real.sqrt n)⁻¹ * ∑ i : Fin n, (-(V⁻¹) * ψ θ₀ (obs n x i))) := by
  refine tendstoInProbArray_iff_isLittleOPA.2 ?_
  refine IsLittleOPA.congr
    (m_estimator_asymptotically_linear_array obs P ψ θ θ₀ V r hV hscore hθ₀ hclt hb hb' hc)
    (fun n x => ?_)
  rw [empProc_eq_influence_sum obs P ψ θ₀ V hθ₀ n x]
  ring

end Stochastic
