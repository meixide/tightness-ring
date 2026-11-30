/-
# Interoperation: the same calculus on triangular arrays

Every Lean development of statistical theory published in 2026 works on a
*triangular array*: the sample of size `n` lives in `Fin n → Ω` carrying the
product measure `Measure.pi`, so both the space and the measure change with `n`.
`OpRing.lean` fixes a single `Ω`, which is convenient but does not plug in.

This file removes that obstacle.  `IsBigOPA` / `IsLittleOPA` are the stochastic
order symbols for an arbitrary family `μ : ∀ n, Measure (α n)`; the whole ring and
ideal structure survives verbatim (`OP1A`, `oP1A`), the fixed-`Ω` library is the
special case (`isBigOPA_const_space_iff`), and the array form is *definitionally*
the shape the other developments already speak.

Concretely, without editing a line of anyone else's code:

* `tendstoInProbArray_iff_isLittleOPA` — their convergence-in-probability
  predicate, stated with `Tendsto … (𝓝 0)` over `Measure.pi`, is our `o_P(1)`.
* `asymptoticallyLinearAt_of_isLittleOPA` — hands back, as restated here, the
  predicate that Wei–Zheng–Fang–Lu **assume** (their `asympLinear_25_54` field, whose docstring
  says the empirical-process content is "not proved here").
* `HasRateA.of_tailBound` — converts a `lean-rademacher`-shaped tail bound
  ("with probability `1-δ`, the deviation is at most `b δ n`") into a rate.
* `asymptoticallyLinearAt_of_tailBound` — the end-to-end composite: a
  finite-sample bound of the shape group 1 proves, through our ideal arithmetic,
  into the hypothesis group 3 consumes.
-/
import TightnessRing.OpRing

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Stochastic

/-! ## Stochastic order symbols on a triangular array -/

section Array

variable {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] (μ : ∀ n, Measure (α n))

/-- `O_P(1)` for a triangular array: the space and measure may vary with `n`. -/
def IsBigOPA (X : ∀ n, α n → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, μ n {x | M < ‖X n x‖} ≤ ε

/-- `o_P(1)` for a triangular array. -/
def IsLittleOPA (X : ∀ n, α n → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, μ n {x | δ < ‖X n x‖} ≤ ε

variable {μ}

/-- The union bound, now for a varying measure. -/
theorem measA_lt_norm_le_add {n : ℕ} {f g h : α n → ℝ} {a b c : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ a → ‖g x‖ ≤ b → ‖h x‖ ≤ c) :
    μ n {x | c < ‖h x‖} ≤ μ n {x | a < ‖f x‖} + μ n {x | b < ‖g x‖} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  exact absurd (hbound x hcon.1 hcon.2) (not_le.mpr hx)

theorem IsBigOPA.of_norm_eq {X Y : ∀ n, α n → ℝ} (hX : IsBigOPA μ X)
    (h : ∀ n x, ‖Y n x‖ = ‖X n x‖) : IsBigOPA μ Y := by
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := hX ε hε
  exact ⟨M, hM, N, fun n hn => by simpa only [h] using hN n hn⟩

theorem IsLittleOPA.of_norm_eq {X Y : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X)
    (h : ∀ n x, ‖Y n x‖ = ‖X n x‖) : IsLittleOPA μ Y := by
  intro δ hδ ε hε
  obtain ⟨N, hN⟩ := hX δ hδ ε hε
  exact ⟨N, fun n hn => by simpa only [h] using hN n hn⟩

theorem IsBigOPA.congr {X Y : ∀ n, α n → ℝ} (hX : IsBigOPA μ X) (h : ∀ n x, Y n x = X n x) :
    IsBigOPA μ Y := hX.of_norm_eq fun n x => by rw [h]

theorem IsLittleOPA.congr {X Y : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X) (h : ∀ n x, Y n x = X n x) :
    IsLittleOPA μ Y := hX.of_norm_eq fun n x => by rw [h]

theorem IsLittleOPA.isBigOPA {X : ∀ n, α n → ℝ} (h : IsLittleOPA μ X) : IsBigOPA μ X := by
  intro ε hε
  obtain ⟨N, hN⟩ := h 1 one_pos ε hε
  exact ⟨1, one_pos, N, hN⟩

theorem isBigOPA_const (c : ℝ) : IsBigOPA μ (fun _ _ => c) := by
  intro ε _
  refine ⟨‖c‖ + 1, by positivity, 0, fun n _ => ?_⟩
  have h : {x : α n | ‖c‖ + 1 < ‖(fun _ _ => c : ∀ n, α n → ℝ) n x‖} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith
  rw [h, measure_empty]
  exact zero_le

theorem IsBigOPA.zero : IsBigOPA μ (0 : ∀ n, α n → ℝ) := isBigOPA_const 0
theorem IsBigOPA.one : IsBigOPA μ (1 : ∀ n, α n → ℝ) := isBigOPA_const 1

theorem IsBigOPA.neg {X : ∀ n, α n → ℝ} (hX : IsBigOPA μ X) : IsBigOPA μ (-X) :=
  hX.of_norm_eq fun _ _ => norm_neg _

theorem IsBigOPA.add {X Y : ∀ n, α n → ℝ} (hX : IsBigOPA μ X) (hY : IsBigOPA μ Y) :
    IsBigOPA μ (X + Y) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂, N₂, h₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ + M₂, by linarith, max N₁ N₂, fun n hn => ?_⟩
  calc μ n {x | M₁ + M₂ < ‖(X + Y) n x‖}
      ≤ μ n {x | M₁ < ‖X n x‖} + μ n {x | M₂ < ‖Y n x‖} := by
        refine measA_lt_norm_le_add (fun x hx hy => ?_)
        calc ‖(X + Y) n x‖ ≤ ‖X n x‖ + ‖Y n x‖ := norm_add_le _ _
          _ ≤ M₁ + M₂ := by linarith
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsBigOPA.mul {X Y : ∀ n, α n → ℝ} (hX : IsBigOPA μ X) (hY : IsBigOPA μ Y) :
    IsBigOPA μ (X * Y) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂, N₂, h₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ * M₂, by positivity, max N₁ N₂, fun n hn => ?_⟩
  calc μ n {x | M₁ * M₂ < ‖(X * Y) n x‖}
      ≤ μ n {x | M₁ < ‖X n x‖} + μ n {x | M₂ < ‖Y n x‖} := by
        refine measA_lt_norm_le_add (fun x hx hy => ?_)
        calc ‖(X * Y) n x‖ ≤ ‖X n x‖ * ‖Y n x‖ := norm_mul_le _ _
          _ ≤ M₁ * M₂ := mul_le_mul hx hy (norm_nonneg _) hM₁.le
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsLittleOPA.zero : IsLittleOPA μ (0 : ∀ n, α n → ℝ) := by
  intro δ hδ ε _
  refine ⟨0, fun n _ => ?_⟩
  have h : {x : α n | δ < ‖(0 : ∀ n, α n → ℝ) n x‖} = ∅ := by
    ext x
    simp only [Pi.zero_apply, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_lt]
    exact hδ.le
  rw [h, measure_empty]
  exact zero_le

theorem IsLittleOPA.neg {X : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X) : IsLittleOPA μ (-X) :=
  hX.of_norm_eq fun _ _ => norm_neg _

/-- Slutsky, on arrays. -/
theorem IsLittleOPA.add {X Y : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X) (hY : IsLittleOPA μ Y) :
    IsLittleOPA μ (X + Y) := by
  intro δ hδ ε hε
  obtain ⟨N₁, h₁⟩ := hX (δ / 2) (by linarith) (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N₂, h₂⟩ := hY (δ / 2) (by linarith) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc μ n {x | δ < ‖(X + Y) n x‖}
      ≤ μ n {x | δ / 2 < ‖X n x‖} + μ n {x | δ / 2 < ‖Y n x‖} := by
        refine measA_lt_norm_le_add (fun x hx hy => ?_)
        calc ‖(X + Y) n x‖ ≤ ‖X n x‖ + ‖Y n x‖ := norm_add_le _ _
          _ ≤ δ := by linarith
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsLittleOPA.sub {X Y : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X) (hY : IsLittleOPA μ Y) :
    IsLittleOPA μ (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Absorption `A · I ⊆ I`, on arrays: the ideal property survives. -/
theorem IsLittleOPA.bigOPA_mul {X Y : ∀ n, α n → ℝ} (hX : IsBigOPA μ X) (hY : IsLittleOPA μ Y) :
    IsLittleOPA μ (X * Y) := by
  intro δ hδ ε hε
  obtain ⟨M, hM, N₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N₂, h₂⟩ := hY (δ / M) (by positivity) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc μ n {x | δ < ‖(X * Y) n x‖}
      ≤ μ n {x | M < ‖X n x‖} + μ n {x | δ / M < ‖Y n x‖} := by
        refine measA_lt_norm_le_add (fun x hx hy => ?_)
        calc ‖(X * Y) n x‖ ≤ ‖X n x‖ * ‖Y n x‖ := norm_mul_le _ _
          _ ≤ M * (δ / M) := mul_le_mul hx hy (norm_nonneg _) hM.le
          _ = δ := by field_simp
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsBigOPA.sub {X Y : ∀ n, α n → ℝ} (hX : IsBigOPA μ X) (hY : IsBigOPA μ Y) :
    IsBigOPA μ (X - Y) := by
  simpa only [sub_eq_add_neg] using IsBigOPA.add hX (IsBigOPA.neg hY)

theorem IsLittleOPA.mul_bigOPA {X Y : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X) (hY : IsBigOPA μ Y) :
    IsLittleOPA μ (X * Y) :=
  IsLittleOPA.congr (IsLittleOPA.bigOPA_mul hY hX) (fun _ _ => mul_comm _ _)

theorem IsLittleOPA.const_mul (c : ℝ) {X : ∀ n, α n → ℝ} (hX : IsLittleOPA μ X) :
    IsLittleOPA μ (fun n x => c * X n x) :=
  IsLittleOPA.congr (IsLittleOPA.bigOPA_mul (isBigOPA_const c) hX) (fun _ _ => rfl)

/-- A uniformly bounded array is tight. -/
theorem isBigOPA_of_bounded {X : ∀ n, α n → ℝ} {C : ℝ} (h : ∀ n x, ‖X n x‖ ≤ C) :
    IsBigOPA μ X := by
  intro ε _
  refine ⟨|C| + 1, by positivity, 0, fun n _ => ?_⟩
  have hset : {x : α n | |C| + 1 < ‖X n x‖} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith [h n x, le_abs_self C]
  rw [hset, measure_empty]
  exact zero_le

/-- Domination. -/
theorem IsLittleOPA.of_le {X Y : ∀ n, α n → ℝ} (hY : IsLittleOPA μ Y)
    (hle : ∀ n x, ‖X n x‖ ≤ ‖Y n x‖) : IsLittleOPA μ X := by
  intro δ hδ ε hε
  obtain ⟨N, hN⟩ := hY δ hδ ε hε
  refine ⟨N, fun n hn => le_trans (measure_mono ?_) (hN n hn)⟩
  exact fun x hx => lt_of_lt_of_le hx (hle n x)

variable (μ)

/-- **The ring, on arrays.**  `O_P(1)` is a subring of `∀ n, α n → ℝ`. -/
def OP1A : Subring (∀ n, α n → ℝ) where
  carrier := {X | IsBigOPA μ X}
  zero_mem' := IsBigOPA.zero
  one_mem' := IsBigOPA.one
  add_mem' := IsBigOPA.add
  mul_mem' := IsBigOPA.mul
  neg_mem' := IsBigOPA.neg

/-- **The ideal, on arrays.** -/
def oP1A : Ideal (OP1A μ) where
  carrier := {X | IsLittleOPA μ (X : ∀ n, α n → ℝ)}
  zero_mem' := IsLittleOPA.zero
  add_mem' := fun hx hy => IsLittleOPA.add hx hy
  smul_mem' := fun c _ hx => IsLittleOPA.bigOPA_mul c.2 hx

end Array

/-! ## The fixed-space library is the constant array -/

section Specialize

variable {Ω : Type*} [MeasureSpace Ω]

@[simp] theorem isBigOPA_const_space_iff {X : ℕ → Ω → ℝ} :
    IsBigOPA (α := fun _ => Ω) (fun _ : ℕ => (ℙ : Measure Ω)) X ↔ IsBigOP X := by
  unfold IsBigOPA IsBigOP; rfl

@[simp] theorem isLittleOPA_const_space_iff {X : ℕ → Ω → ℝ} :
    IsLittleOPA (α := fun _ => Ω) (fun _ : ℕ => (ℙ : Measure Ω)) X ↔ IsLittleOP X := by
  unfold IsLittleOPA IsLittleOP; rfl

end Specialize

/-! ## Bridge to Wei–Zheng–Fang–Lu (`Lean-Asymptotic-Statistical-Theory`)

Their `AsymptoticStatistics.Core.EfficiencyOperational.AsymptoticallyLinearAt` is

```
∀ ε > 0, Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
    {X | ε ≤ |√n * (T n X - c) - (√n)⁻¹ * ∑ i, φ (X i)|}) atTop (𝓝 0)
```

i.e. convergence in probability to `0` of the linearisation residual, on the
triangular array `Fin n → Ω`.  `TendstoInProbArray` below is that predicate with
the residual abstracted, so the bridge applies verbatim once their package is a
dependency — nothing on their side changes. -/

section WeiEtAl

variable {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] {μ : ∀ n, Measure (α n)}

/-- Convergence in probability along a triangular array, written exactly as the
other developments write it. -/
def TendstoInProbArray (μ : ∀ n, Measure (α n)) (X : ∀ n, α n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {x | ε ≤ |X n x|}) atTop (𝓝 0)

/-- **Their predicate is our ideal membership.** -/
theorem tendstoInProbArray_iff_isLittleOPA {X : ∀ n, α n → ℝ} :
    TendstoInProbArray μ X ↔ IsLittleOPA μ X := by
  constructor
  · intro h δ hδ ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h (δ / 2) (by linarith)).eventually_lt_const hε)
    refine ⟨N, fun n hn => le_trans (measure_mono ?_) (hN n hn).le⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
    linarith
  · intro h ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    obtain ⟨N, hN⟩ := h (ε / 2) (by linarith) γ hγ
    refine eventually_atTop.2 ⟨N, fun n hn => le_trans (measure_mono ?_) (hN n hn)⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
    linarith

/-- **The handoff.**  Anything our calculus shows to be `o_P(1)` yields the
asymptotic-linearity predicate that their efficiency theorems take as an
assumption — their `asympLinear_25_54` field, documented as "not proved here" —
as restated in this file; type-checking against their declaration awaits a
common toolchain. -/
theorem asymptoticallyLinearAt_of_isLittleOPA
    {T : ∀ n, α n → ℝ} {lin : ∀ n, α n → ℝ} {c : ℝ}
    (h : IsLittleOPA μ (fun n x => Real.sqrt n * (T n x - c) - lin n x)) :
    TendstoInProbArray μ (fun n x => Real.sqrt n * (T n x - c) - lin n x) :=
  tendstoInProbArray_iff_isLittleOPA.2 h

end WeiEtAl

/-! ## Bridge from `lean-rademacher` (Sonoda et al.) and concentration bounds

A finite-sample theorem in that library concludes, for each confidence level `δ`,
that some deviation is at most an explicit `b δ n` with probability at least
`1 - δ`.  `HasTailBoundA` is that shape; `HasRateA` is ours. -/

section Concentration

variable {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] {μ : ∀ n, Measure (α n)}

/-- The shape a concentration theorem delivers: with probability at least `1-δ`,
`‖X n‖ ≤ b δ n`. -/
def HasTailBoundA (μ : ∀ n, Measure (α n)) (X : ∀ n, α n → ℝ) (b : ℝ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ n, μ n {x | b δ n < ‖X n x‖} ≤ ENNReal.ofReal δ

/-- Our rate predicate, on arrays. -/
def HasRateA (μ : ∀ n, Measure (α n)) (X : ∀ n, α n → ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, μ n {x | C * R n < ‖X n x‖} ≤ δ

theorem exists_real_le (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ENNReal.ofReal r ≤ δ := by
  rcases eq_or_ne δ ∞ with rfl | hfin
  · exact ⟨1 / 2, by norm_num, by norm_num, le_top⟩
  · have hpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hfin
    refine ⟨min δ.toReal (1 / 2), lt_min hpos (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    calc ENNReal.ofReal (min δ.toReal (1 / 2)) ≤ ENNReal.ofReal δ.toReal :=
          ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = δ := ENNReal.ofReal_toReal hfin

/-- **Adapter.**  A tail bound whose profile factors as `b δ n ≤ C(δ) · R n` — the
usual `√(log(1/δ)/n)`, `√(d/n)`, entropy-integral shapes all do — is a rate. -/
theorem HasRateA.of_tailBound {X : ∀ n, α n → ℝ} {b : ℝ → ℕ → ℝ} {R : ℕ → ℝ}
    (hb : HasTailBoundA μ X b)
    (hfac : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n, b δ n ≤ C * R n) :
    HasRateA μ X R := by
  intro δ hδ
  obtain ⟨r, hr0, hr1, hrle⟩ := exists_real_le δ hδ
  obtain ⟨C, hC, hCb⟩ := hfac r hr0 hr1
  refine ⟨C, hC, 0, fun n _ => ?_⟩
  refine le_trans (le_trans (measure_mono ?_) (hb r hr0 hr1 n)) hrle
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  exact lt_of_le_of_lt (hCb n) hx

/-- A vanishing rate collapses to `o_P(1)`, on arrays. -/
theorem HasRateA.isLittleOPA {X : ∀ n, α n → ℝ} {R : ℕ → ℝ}
    (hX : HasRateA μ X R) (hR : Tendsto R atTop (𝓝 0)) : IsLittleOPA μ X := by
  intro γ hγ ε hε
  obtain ⟨C, hC, N, hN⟩ := hX ε hε
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hR.eventually_lt_const (u := γ / C) (by positivity))
  refine ⟨max N N', fun n hn => le_trans (measure_mono ?_) (hN n (le_of_max_le_left hn))⟩
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hlt : C * R n < γ := by
    calc C * R n < C * (γ / C) := mul_lt_mul_of_pos_left (hN' n (le_of_max_le_right hn)) hC
      _ = γ := by field_simp
  exact lt_of_lt_of_le hlt hx.le

/-- **End to end.**  A finite-sample bound of the shape group 1 proves, carried by
our ideal arithmetic, becomes the asymptotic-linearity hypothesis group 3 assumes.
Neither side's development is modified. -/
theorem asymptoticallyLinearAt_of_tailBound
    {T : ∀ n, α n → ℝ} {lin : ∀ n, α n → ℝ} {c : ℝ}
    {b : ℝ → ℕ → ℝ} {R : ℕ → ℝ}
    (htail : HasTailBoundA μ (fun n x => Real.sqrt n * (T n x - c) - lin n x) b)
    (hfac : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n, b δ n ≤ C * R n)
    (hR : Tendsto R atTop (𝓝 0)) :
    TendstoInProbArray μ (fun n x => Real.sqrt n * (T n x - c) - lin n x) :=
  asymptoticallyLinearAt_of_isLittleOPA
    ((HasRateA.of_tailBound htail hfac).isLittleOPA hR)

end Concentration

end Stochastic
