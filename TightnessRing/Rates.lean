/-
# Rates as ideal membership: composing finite-sample bounds

Concentration-based learning theory (Rademacher complexity, chaining, Dudley's
entropy integral, …) delivers results of the shape

  "with probability at least `1 - δ`, `‖Xₙ‖ ≤ C(δ) · Rₙ`".

`HasRate X R` below is exactly that shape.  For positive rates it is membership
in the principal ideal `R · O_P(1)`; that identification is not formalised here,
and the composition rules are proved directly for the tail-bound definition.
The point of this file is that once
such bounds are phrased as membership in the ideals of `OpRing.lean`, *composing*
them is algebra rather than fresh `ε`–`δ` bookkeeping: sums, products and
deterministic rescalings of rate statements are one-line consequences, and any
vanishing rate collapses to `o_P(1)` automatically.

Two worked compositions:

* `excessRisk_hasRate` — the ERM oracle inequality: one uniform deviation bound
  used twice, plus the empirical optimality inequality, gives the excess risk at
  the same rate, hence consistency whenever the rate vanishes.
* `isLittleOP_sqrt_mul_of_product_rate` — the *product-rate* (double machine
  learning) condition: two **different** nuisance bounds, at rates `R₁` and `R₂`
  from any finite-sample theory, combine multiplicatively, so `√n R₁ R₂ → 0`
  makes the bias term negligible and asymptotic linearity survives.
-/
import TightnessRing.OpRing

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Stochastic

variable {Ω : Type*} [MeasureSpace Ω]

/-! ## Finite-sample bounds, as a predicate -/

/-- `HasRate X R`: for every confidence level `δ` there is a constant `C` with
`ℙ(‖Xₙ‖ > C · Rₙ) ≤ δ` for all large `n`.  This is `X ∈ O_P(R)`, and for `R ≡ 1`
it is literally `IsBigOP` (`hasRate_one_iff`). -/
def HasRate (X : ℕ → Ω → ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ℙ {ω | C * R n < ‖X n ω‖} ≤ δ

theorem hasRate_one_iff {X : ℕ → Ω → ℝ} : HasRate X (fun _ => 1) ↔ IsBigOP X := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, N, hN⟩ := h ε hε
    exact ⟨C, hC, N, fun n hn => by simpa using hN n hn⟩
  · intro h ε hε
    obtain ⟨M, hM, N, hN⟩ := h ε hε
    exact ⟨M, hM, N, fun n hn => by simpa using hN n hn⟩

/-- A sequence dominated by one with a rate has the same rate. -/
theorem HasRate.of_le {X Y : ℕ → Ω → ℝ} {R : ℕ → ℝ} (hY : HasRate Y R)
    (hle : ∀ n ω, ‖X n ω‖ ≤ ‖Y n ω‖) : HasRate X R := by
  intro δ hδ
  obtain ⟨C, hC, N, hN⟩ := hY δ hδ
  refine ⟨C, hC, N, fun n hn => le_trans (measure_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_lt_of_le hω (hle n ω)

/-- Deterministic rescaling: `aₙ Xₙ` has rate `|aₙ| Rₙ`. -/
theorem HasRate.deterministic_mul {X : ℕ → Ω → ℝ} {R : ℕ → ℝ} (a : ℕ → ℝ)
    (hX : HasRate X R) : HasRate (fun n ω => a n * X n ω) (fun n => |a n| * R n) := by
  intro δ hδ
  obtain ⟨C, hC, N, hN⟩ := hX δ hδ
  refine ⟨C, hC, N, fun n hn => le_trans (measure_mono ?_) (hN n hn)⟩
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul] at hω ⊢
  rw [show C * (|a n| * R n) = |a n| * (C * R n) from by ring] at hω
  exact lt_of_mul_lt_mul_left hω (abs_nonneg _)

/-- **Two bounds add.**  `O_P(R) + O_P(S) ⊆ O_P(R + S)`. -/
theorem HasRate.add {X Y : ℕ → Ω → ℝ} {R S : ℕ → ℝ}
    (hR : ∀ n, 0 ≤ R n) (hS : ∀ n, 0 ≤ S n)
    (hX : HasRate X R) (hY : HasRate Y S) :
    HasRate (X + Y) (fun n => R n + S n) := by
  intro δ hδ
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | max C₁ C₂ * (R n + S n) < ‖(X + Y) n ω‖}
      ≤ ℙ {ω | C₁ * R n < ‖X n ω‖} + ℙ {ω | C₂ * S n < ‖Y n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hx hy => ?_)
        have e₁ : C₁ * R n ≤ max C₁ C₂ * R n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hR n)
        have e₂ : C₂ * S n ≤ max C₁ C₂ * S n :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hS n)
        calc ‖(X + Y) n ω‖ ≤ ‖X n ω‖ + ‖Y n ω‖ := norm_add_le _ _
          _ ≤ max C₁ C₂ * (R n + S n) := by nlinarith
    _ ≤ δ / 2 + δ / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = δ := ENNReal.add_halves δ

/-- **Two bounds multiply.**  `O_P(R) · O_P(S) ⊆ O_P(R · S)`.  This is the
ideal-arithmetic step behind the product-rate condition below. -/
theorem HasRate.mul {X Y : ℕ → Ω → ℝ} {R S : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n)
    (hX : HasRate X R) (hY : HasRate Y S) :
    HasRate (X * Y) (fun n => R n * S n) := by
  intro δ hδ
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨C₁ * C₂, by positivity, max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | C₁ * C₂ * (R n * S n) < ‖(X * Y) n ω‖}
      ≤ ℙ {ω | C₁ * R n < ‖X n ω‖} + ℙ {ω | C₂ * S n < ‖Y n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hx hy => ?_)
        have hx0 : (0:ℝ) ≤ C₁ * R n := mul_nonneg hC₁.le (hR n)
        calc ‖(X * Y) n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖ := norm_mul_le _ _
          _ ≤ (C₁ * R n) * (C₂ * S n) := mul_le_mul hx hy (norm_nonneg _) hx0
          _ = C₁ * C₂ * (R n * S n) := by ring
    _ ≤ δ / 2 + δ / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = δ := ENNReal.add_halves δ

/-- **A vanishing rate is `o_P(1)`.**  Consistency comes free from any rate. -/
theorem HasRate.isLittleOP {X : ℕ → Ω → ℝ} {R : ℕ → ℝ}
    (hX : HasRate X R) (hR : Tendsto R atTop (𝓝 0)) : IsLittleOP X := by
  intro γ hγ ε hε
  obtain ⟨C, hC, N, hN⟩ := hX ε hε
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hR.eventually_lt_const (u := γ / C) (by positivity))
  refine ⟨max N N', fun n hn => ?_⟩
  refine le_trans (measure_mono ?_) (hN n (le_of_max_le_left hn))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlt : C * R n < γ := by
    have := hN' n (le_of_max_le_right hn)
    calc C * R n < C * (γ / C) := mul_lt_mul_of_pos_left this hC
      _ = γ := by field_simp
  exact lt_of_lt_of_le hlt hω.le

/-! ## Composition 1 — the ERM oracle inequality

One uniform deviation bound, used on both sides of the empirical optimality
inequality.  `D n ω` is any sequence dominating the deviation of the empirical
risk from the population risk, uniformly over the hypothesis class — exactly what
a Rademacher or chaining bound produces. -/

section ERM

variable {H : Type*}

omit [MeasureSpace Ω] in
omit [MeasureSpace Ω] in
/-- Excess risk of an empirical risk minimiser is at most twice the uniform
deviation.  Pure pointwise algebra; no probability yet. -/
theorem excessRisk_le_two_mul {L : H → ℝ} {Lhat : ℕ → Ω → H → ℝ} {hhat : ℕ → Ω → H} {h₀ : H}
    {D : ℕ → Ω → ℝ}
    (hdev : ∀ n ω h, |Lhat n ω h - L h| ≤ D n ω)
    (hopt : ∀ n ω, Lhat n ω (hhat n ω) ≤ Lhat n ω h₀) (n : ℕ) (ω : Ω) :
    L (hhat n ω) - L h₀ ≤ 2 * D n ω := by
  have e₁ : L (hhat n ω) - Lhat n ω (hhat n ω) ≤ D n ω := by
    have := abs_le.1 (hdev n ω (hhat n ω)); linarith [this.1, this.2]
  have e₂ : Lhat n ω h₀ - L h₀ ≤ D n ω := by
    have := abs_le.1 (hdev n ω h₀); linarith [this.1, this.2]
  linarith [hopt n ω]

/-- **The oracle inequality, as a rate statement.**  If the uniform deviation has
rate `R`, so does the excess risk of the empirical risk minimiser. -/
theorem excessRisk_hasRate {L : H → ℝ} {Lhat : ℕ → Ω → H → ℝ} {hhat : ℕ → Ω → H} {h₀ : H}
    {D : ℕ → Ω → ℝ} {R : ℕ → ℝ}
    (hdev : ∀ n ω h, |Lhat n ω h - L h| ≤ D n ω)
    (hopt : ∀ n ω, Lhat n ω (hhat n ω) ≤ Lhat n ω h₀)
    (hmin : ∀ h, L h₀ ≤ L h)
    (hD : HasRate D R) :
    HasRate (fun n ω => L (hhat n ω) - L h₀) (fun n => 2 * R n) := by
  have h2D : HasRate (fun n ω => 2 * D n ω) (fun n => |(2:ℝ)| * R n) :=
    hD.deterministic_mul (fun _ => 2)
  have hrw : (fun n => |(2:ℝ)| * R n) = fun n => 2 * R n := by
    funext n; rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [hrw] at h2D
  refine h2D.of_le (fun n ω => ?_)
  have hnn : 0 ≤ L (hhat n ω) - L h₀ := by linarith [hmin (hhat n ω)]
  have hub := excessRisk_le_two_mul hdev hopt n ω
  have hDnn : 0 ≤ D n ω := by
    have := abs_nonneg (Lhat n ω h₀ - L h₀); linarith [hdev n ω h₀, this]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * D n ω)]
  exact hub

/-- Consistency of the empirical risk minimiser: immediate once the deviation
rate vanishes.  No `ε`–`δ` argument is repeated — it is `HasRate.isLittleOP`. -/
theorem excessRisk_isLittleOP {L : H → ℝ} {Lhat : ℕ → Ω → H → ℝ} {hhat : ℕ → Ω → H} {h₀ : H}
    {D : ℕ → Ω → ℝ} {R : ℕ → ℝ}
    (hdev : ∀ n ω h, |Lhat n ω h - L h| ≤ D n ω)
    (hopt : ∀ n ω, Lhat n ω (hhat n ω) ≤ Lhat n ω h₀)
    (hmin : ∀ h, L h₀ ≤ L h)
    (hD : HasRate D R) (hR : Tendsto R atTop (𝓝 0)) :
    IsLittleOP (fun n ω => L (hhat n ω) - L h₀) :=
  (excessRisk_hasRate hdev hopt hmin hD).isLittleOP (by simpa using hR.const_mul (2 : ℝ))

end ERM

/-! ## Composition 2 — the product-rate (double machine learning) condition

Here two genuinely *different* finite-sample bounds are combined.  In a
semiparametric problem the first-order bias is controlled by a product of two
nuisance estimation errors; each may be estimated by any machine-learning
procedure with any finite-sample guarantee.  The classical requirement is that
the *product* of the rates be `o(n^{-1/2})`, which is weaker than either rate
being so — this is what makes double machine learning work. -/

/-- **Product-rate theorem.**  If two nuisance errors have rates `R₁` and `R₂`
from any finite-sample theory, the bias they jointly control is negligible at the
`√n` scale as soon as `√n R₁ R₂ → 0`.  Everything after the two input bounds is
ideal arithmetic. -/
theorem isLittleOP_sqrt_mul_of_product_rate {E₁ E₂ B : ℕ → Ω → ℝ} {R₁ R₂ : ℕ → ℝ}
    (hR₁ : ∀ n, 0 ≤ R₁ n)
    (h₁ : HasRate E₁ R₁) (h₂ : HasRate E₂ R₂)
    (hbias : ∀ n ω, ‖B n ω‖ ≤ ‖E₁ n ω‖ * ‖E₂ n ω‖)
    (hprod : Tendsto (fun n : ℕ => Real.sqrt n * (R₁ n * R₂ n)) atTop (𝓝 0)) :
    IsLittleOP (fun n ω => Real.sqrt n * B n ω) := by
  -- the two bounds multiply
  have hmul : HasRate (E₁ * E₂) (fun n => R₁ n * R₂ n) := HasRate.mul hR₁ h₁ h₂
  -- the bias inherits the product rate
  have hB : HasRate B (fun n => R₁ n * R₂ n) :=
    hmul.of_le (fun n ω => by
      simpa only [Pi.mul_apply, norm_mul] using hbias n ω)
  -- rescale by √n
  have hscaled : HasRate (fun n ω => Real.sqrt n * B n ω)
      (fun n => |Real.sqrt n| * (R₁ n * R₂ n)) := hB.deterministic_mul _
  have hrw : (fun n : ℕ => |Real.sqrt n| * (R₁ n * R₂ n))
      = fun n : ℕ => Real.sqrt n * (R₁ n * R₂ n) := by
    funext n; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hrw] at hscaled
  -- a vanishing rate is `o_P(1)`
  exact hscaled.isLittleOP hprod

/-- The rate condition holds for polynomial nuisance rates `n^{-α}`, `n^{-β}`
with `α + β > 1/2` — the standard double-machine-learning requirement, which
neither rate need satisfy alone. -/
theorem sqrt_mul_polynomial_rate_tendsto_zero {α β : ℝ} (h : 1 / 2 < α + β) :
    Tendsto (fun n : ℕ => Real.sqrt n * ((n : ℝ) ^ (-α) * (n : ℝ) ^ (-β))) atTop (𝓝 0) := by
  have hy : 0 < (α + β) - 1 / 2 := by linarith
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((α + β) - 1 / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  congr 1
  ring

end Stochastic
