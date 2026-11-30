/-
# The ring of uniform tightness

A formalisation of the algebraic structure behind the usual "rules of calculus"
for stochastic order symbols:

* `O_P(1) + O_P(1) = O_P(1)`,  `O_P(1) · O_P(1) = O_P(1)`
* `o_P(1) + o_P(1) = o_P(1)`,  `O_P(1) · o_P(1) = o_P(1)`

The content of this file is that these are not a list of ad-hoc facts but the
statement that

* `A := O_P(1)` is a **commutative subring** of the ring `ℕ → Ω → ℝ` of sequences
  of random variables (`OP1`), and
* `I := o_P(1)` is an **ideal** of `A` (`oP1`),

so that asymptotic statements "`X_n = Y_n + o_P(1)`" are literally *equalities in
the quotient ring* `A ⧸ I` (`asympEq_iff_quotient_eq`).

Reference: C. García Meixide, *The ring of uniform tightness*.
-/
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal Function

namespace Stochastic

variable {Ω : Type*} [MeasureSpace Ω]

/-! ## The two stochastic order symbols -/

/-- `X` is **uniformly tight** / stochastically bounded, written `X ∈ O_P(1)`:
for every `ε > 0` there are a threshold `M > 0` and an index `N` beyond which
`ℙ(‖X n‖ > M) ≤ ε`.

This is the `lim_{M→∞} limsup_n ℙ(‖X n‖ > M) = 0` of the paper, unfolded. -/
def IsBigOP (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, ℙ {ω | M < ‖X n ω‖} ≤ ε

/-- `X` **converges to zero in probability**, written `X ∈ o_P(1)`. -/
def IsLittleOP (X : ℕ → Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ℙ {ω | δ < ‖X n ω‖} ≤ ε

/-! ## A union bound tailored to the two definitions

Every closure property below is the same argument: a *pointwise* bound
`‖f‖ ≤ a → ‖g‖ ≤ b → ‖h‖ ≤ c` turns into a *probabilistic* bound by taking
complements and a union bound.  Note that no measurability is needed: in Mathlib
a `Measure` is defined on all sets (as an outer measure), and both `measure_mono`
and `measure_union_le` hold unconditionally. -/

/-- The union bound driving all the calculus rules. -/
theorem meas_lt_norm_le_add {f g h : Ω → ℝ} {a b c : ℝ}
    (hbound : ∀ ω, ‖f ω‖ ≤ a → ‖g ω‖ ≤ b → ‖h ω‖ ≤ c) :
    ℙ {ω | c < ‖h ω‖} ≤ ℙ {ω | a < ‖f ω‖} + ℙ {ω | b < ‖g ω‖} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  exact absurd (hbound ω hcon.1 hcon.2) (not_le.mpr hω)

/-! ## Transfer along equal norms -/

theorem IsBigOP.of_norm_eq {X Y : ℕ → Ω → ℝ} (hX : IsBigOP X)
    (h : ∀ n ω, ‖Y n ω‖ = ‖X n ω‖) : IsBigOP Y := by
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := hX ε hε
  exact ⟨M, hM, N, fun n hn => by simpa only [h] using hN n hn⟩

theorem IsLittleOP.of_norm_eq {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP X)
    (h : ∀ n ω, ‖Y n ω‖ = ‖X n ω‖) : IsLittleOP Y := by
  intro δ hδ ε hε
  obtain ⟨N, hN⟩ := hX δ hδ ε hε
  exact ⟨N, fun n hn => by simpa only [h] using hN n hn⟩

theorem IsBigOP.congr {X Y : ℕ → Ω → ℝ} (hX : IsBigOP X) (h : ∀ n ω, Y n ω = X n ω) :
    IsBigOP Y := hX.of_norm_eq fun n ω => by rw [h]

theorem IsLittleOP.congr {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP X) (h : ∀ n ω, Y n ω = X n ω) :
    IsLittleOP Y := hX.of_norm_eq fun n ω => by rw [h]

/-! ## `o_P(1) ⊆ O_P(1)` -/

/-- A sequence converging to zero in probability is uniformly tight. -/
theorem IsLittleOP.isBigOP {X : ℕ → Ω → ℝ} (h : IsLittleOP X) : IsBigOP X := by
  intro ε hε
  obtain ⟨N, hN⟩ := h 1 one_pos ε hε
  exact ⟨1, one_pos, N, hN⟩

/-! ## Closure properties of `O_P(1)` -/

theorem isBigOP_const (c : ℝ) : IsBigOP ((fun _ _ => c : ℕ → Ω → ℝ)) := by
  intro ε _
  refine ⟨‖c‖ + 1, by positivity, 0, fun n _ => ?_⟩
  have h : {ω : Ω | ‖c‖ + 1 < ‖(fun _ _ => c : ℕ → Ω → ℝ) n ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith
  rw [h, measure_empty]
  exact zero_le

theorem IsBigOP.zero : IsBigOP (0 : ℕ → Ω → ℝ) := isBigOP_const 0

theorem IsBigOP.one : IsBigOP (1 : ℕ → Ω → ℝ) := isBigOP_const 1

theorem IsBigOP.neg {X : ℕ → Ω → ℝ} (hX : IsBigOP X) : IsBigOP (-X) :=
  hX.of_norm_eq fun _ _ => norm_neg _

/-- `O_P(1) + O_P(1) = O_P(1)`. -/
theorem IsBigOP.add {X Y : ℕ → Ω → ℝ} (hX : IsBigOP X) (hY : IsBigOP Y) : IsBigOP (X + Y) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂, N₂, h₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ + M₂, by linarith, max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | M₁ + M₂ < ‖(X + Y) n ω‖}
      ≤ ℙ {ω | M₁ < ‖X n ω‖} + ℙ {ω | M₂ < ‖Y n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hx hy => ?_)
        calc ‖(X + Y) n ω‖ ≤ ‖X n ω‖ + ‖Y n ω‖ := norm_add_le _ _
          _ ≤ M₁ + M₂ := by linarith
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

/-- `O_P(1) · O_P(1) = O_P(1)`. -/
theorem IsBigOP.mul {X Y : ℕ → Ω → ℝ} (hX : IsBigOP X) (hY : IsBigOP Y) : IsBigOP (X * Y) := by
  intro ε hε
  obtain ⟨M₁, hM₁, N₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, hM₂, N₂, h₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ * M₂, by positivity, max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | M₁ * M₂ < ‖(X * Y) n ω‖}
      ≤ ℙ {ω | M₁ < ‖X n ω‖} + ℙ {ω | M₂ < ‖Y n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hx hy => ?_)
        calc ‖(X * Y) n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖ := norm_mul_le _ _
          _ ≤ M₁ * M₂ := mul_le_mul hx hy (norm_nonneg _) hM₁.le
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsBigOP.sub {X Y : ℕ → Ω → ℝ} (hX : IsBigOP X) (hY : IsBigOP Y) : IsBigOP (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-! ## Closure properties of `o_P(1)` -/

theorem IsLittleOP.zero : IsLittleOP (0 : ℕ → Ω → ℝ) := by
  intro δ hδ ε _
  refine ⟨0, fun n _ => ?_⟩
  have h : {ω : Ω | δ < ‖(0 : ℕ → Ω → ℝ) n ω‖} = ∅ := by
    ext ω
    simp only [Pi.zero_apply, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_lt]
    exact hδ.le
  rw [h, measure_empty]
  exact zero_le

theorem IsLittleOP.neg {X : ℕ → Ω → ℝ} (hX : IsLittleOP X) : IsLittleOP (-X) :=
  hX.of_norm_eq fun _ _ => norm_neg _

/-- `o_P(1) + o_P(1) = o_P(1)` (Slutsky). -/
theorem IsLittleOP.add {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP X) (hY : IsLittleOP Y) :
    IsLittleOP (X + Y) := by
  intro δ hδ ε hε
  obtain ⟨N₁, h₁⟩ := hX (δ / 2) (by linarith) (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N₂, h₂⟩ := hY (δ / 2) (by linarith) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | δ < ‖(X + Y) n ω‖}
      ≤ ℙ {ω | δ / 2 < ‖X n ω‖} + ℙ {ω | δ / 2 < ‖Y n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hx hy => ?_)
        calc ‖(X + Y) n ω‖ ≤ ‖X n ω‖ + ‖Y n ω‖ := norm_add_le _ _
          _ ≤ δ := by linarith
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsLittleOP.sub {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP X) (hY : IsLittleOP Y) :
    IsLittleOP (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- **The absorption property**: `O_P(1) · o_P(1) = o_P(1)`.  This is what makes
`o_P(1)` an *ideal* rather than merely a subgroup. -/
theorem IsLittleOP.bigOP_mul {X Y : ℕ → Ω → ℝ} (hX : IsBigOP X) (hY : IsLittleOP Y) :
    IsLittleOP (X * Y) := by
  intro δ hδ ε hε
  obtain ⟨M, hM, N₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N₂, h₂⟩ := hY (δ / M) (by positivity) (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc ℙ {ω | δ < ‖(X * Y) n ω‖}
      ≤ ℙ {ω | M < ‖X n ω‖} + ℙ {ω | δ / M < ‖Y n ω‖} := by
        refine meas_lt_norm_le_add (fun ω hx hy => ?_)
        calc ‖(X * Y) n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖ := norm_mul_le _ _
          _ ≤ M * (δ / M) := mul_le_mul hx hy (norm_nonneg _) hM.le
          _ = δ := by field_simp
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))
    _ = ε := ENNReal.add_halves ε

theorem IsLittleOP.mul_bigOP {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP X) (hY : IsBigOP Y) :
    IsLittleOP (X * Y) := (hX.bigOP_mul hY).congr (fun _ _ => mul_comm _ _)

/-- `o_P(1) · o_P(1) = o_P(1)`. -/
theorem IsLittleOP.mul {X Y : ℕ → Ω → ℝ} (hX : IsLittleOP X) (hY : IsLittleOP Y) :
    IsLittleOP (X * Y) := hY.bigOP_mul hX.isBigOP |>.congr (fun _ _ => rfl)

theorem IsLittleOP.const_mul (c : ℝ) {X : ℕ → Ω → ℝ} (hX : IsLittleOP X) :
    IsLittleOP (fun n ω => c * X n ω) :=
  (hX.bigOP_mul (isBigOP_const c)).congr (fun _ _ => rfl)

theorem IsBigOP.const_mul (c : ℝ) {X : ℕ → Ω → ℝ} (hX : IsBigOP X) :
    IsBigOP (fun n ω => c * X n ω) :=
  ((isBigOP_const c).mul hX).congr (fun _ _ => rfl)

/-- A uniformly bounded sequence is uniformly tight. -/
theorem isBigOP_of_bounded {X : ℕ → Ω → ℝ} {C : ℝ} (h : ∀ n ω, ‖X n ω‖ ≤ C) : IsBigOP X := by
  intro ε _
  refine ⟨|C| + 1, by positivity, 0, fun n _ => ?_⟩
  have hset : {ω : Ω | |C| + 1 < ‖X n ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith [h n ω, le_abs_self C]
  rw [hset, measure_empty]
  exact zero_le

/-! ## The ring `A = O_P(1)` and its ideal `I = o_P(1)` -/

/-- **The ring of uniform tightness.**  `A = O_P(1)`, the stochastically bounded
sequences, is a subring of the ring `ℕ → Ω → ℝ` of *all* sequences of random
variables (with pointwise operations).

The eight ring axioms of the paper are inherited from the ambient ring; the only
mathematical content is closure, i.e. the rules `O_P(1) + O_P(1) = O_P(1)` and
`O_P(1) · O_P(1) = O_P(1)`. -/
def OP1 (Ω : Type*) [MeasureSpace Ω] : Subring (ℕ → Ω → ℝ) where
  carrier := {X | IsBigOP X}
  zero_mem' := IsBigOP.zero
  one_mem' := IsBigOP.one
  add_mem' := IsBigOP.add
  mul_mem' := IsBigOP.mul
  neg_mem' := IsBigOP.neg

@[simp] theorem mem_OP1 {X : ℕ → Ω → ℝ} : X ∈ OP1 Ω ↔ IsBigOP X := Iff.rfl

/-- `O_P(1)` is a *commutative* ring. -/
example : CommRing (OP1 Ω) := inferInstance

/-- **`o_P(1)` is an ideal of `O_P(1)`.**  Additive closure is Slutsky's theorem
`o_P(1) + o_P(1) = o_P(1)`; absorption is `O_P(1) · o_P(1) = o_P(1)`. -/
def oP1 (Ω : Type*) [MeasureSpace Ω] : Ideal (OP1 Ω) where
  carrier := {X | IsLittleOP (X : ℕ → Ω → ℝ)}
  zero_mem' := IsLittleOP.zero
  add_mem' := fun hx hy => IsLittleOP.add hx hy
  smul_mem' := fun c _ hx => IsLittleOP.bigOP_mul c.2 hx

@[simp] theorem mem_oP1 {X : OP1 Ω} : X ∈ oP1 Ω ↔ IsLittleOP (X : ℕ → Ω → ℝ) := Iff.rfl

/-! ## Asymptotic equality is equality in the quotient ring `A ⧸ I` -/

/-- `X ≃ₚ Y` means `X = Y + o_P(1)`: the statistician's asymptotic equality. -/
def AsympEq (X Y : ℕ → Ω → ℝ) : Prop := IsLittleOP (X - Y)

@[inherit_doc] scoped infix:50 " ≃ₚ " => AsympEq

theorem AsympEq.refl (X : ℕ → Ω → ℝ) : X ≃ₚ X :=
  IsLittleOP.zero.congr (fun _ _ => by simp)

theorem AsympEq.symm {X Y : ℕ → Ω → ℝ} (h : X ≃ₚ Y) : Y ≃ₚ X :=
  (IsLittleOP.neg h).congr (fun _ _ => by simp only [Pi.sub_apply, Pi.neg_apply]; ring)

theorem AsympEq.trans {X Y Z : ℕ → Ω → ℝ} (h₁ : X ≃ₚ Y) (h₂ : Y ≃ₚ Z) : X ≃ₚ Z :=
  (IsLittleOP.add h₁ h₂).congr (fun _ _ => by
    simp only [Pi.sub_apply, Pi.add_apply]; ring)

theorem AsympEq.add {X Y X' Y' : ℕ → Ω → ℝ} (h : X ≃ₚ Y) (h' : X' ≃ₚ Y') :
    X + X' ≃ₚ Y + Y' :=
  (IsLittleOP.add h h').congr (fun _ _ => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring)

/-- Products may be replaced up to `o_P(1)`, provided the factors are `O_P(1)`:
this is exactly the well-definedness of multiplication on the quotient ring. -/
theorem AsympEq.mul {X Y X' Y' : ℕ → Ω → ℝ} (hY : IsBigOP Y) (hX' : IsBigOP X')
    (h : X ≃ₚ Y) (h' : X' ≃ₚ Y') : X * X' ≃ₚ Y * Y' :=
  (IsLittleOP.add (IsLittleOP.mul_bigOP h hX') (IsLittleOP.bigOP_mul hY h')).congr (fun _ _ => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)

/-- **The payoff.**  For stochastically bounded sequences, "`X = Y + o_P(1)`" is
literally an equality in the quotient ring `O_P(1) ⧸ o_P(1)`. -/
theorem asympEq_iff_quotient_eq (X Y : OP1 Ω) :
    (X : ℕ → Ω → ℝ) ≃ₚ (Y : ℕ → Ω → ℝ) ↔
      Ideal.Quotient.mk (oP1 Ω) X = Ideal.Quotient.mk (oP1 Ω) Y := by
  rw [Ideal.Quotient.eq]
  exact Iff.rfl

/-! ## Rates: the ideals `o_P(Rₙ)` and `O_P(Rₙ)` -/

/-- `O_P(Rₙ) = {Yₙ Rₙ : Yₙ ∈ O_P(1)}` is the *principal ideal* generated by `Rₙ`. -/
noncomputable def bigOPIdeal (R : OP1 Ω) : Ideal (OP1 Ω) := Ideal.span {R}

/-- `o_P(Rₙ) = {Yₙ Rₙ : Yₙ ∈ o_P(1)}`. -/
def littleOPIdeal (R : OP1 Ω) : Ideal (OP1 Ω) :=
  Submodule.map (LinearMap.mulRight (OP1 Ω) R) (oP1 Ω)

/-- Proposition: `o_P(Rₙ) ⊆ o_P(1)` for every `Rₙ ∈ O_P(1)`.  With the ideal
structure in place this is one line: an ideal absorbs multiplication. -/
theorem littleOPIdeal_le (R : OP1 Ω) : littleOPIdeal R ≤ oP1 Ω := by
  rintro _ ⟨Y, hY, rfl⟩
  exact (oP1 Ω).mul_mem_right R hY

/-- `o_P(Rₙ) ⊆ O_P(Rₙ)`. -/
theorem littleOPIdeal_le_bigOPIdeal (R : OP1 Ω) : littleOPIdeal R ≤ bigOPIdeal R := by
  rintro _ ⟨Y, _, rfl⟩
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-! ## The ideal is proper, and it is not prime

Both remarks of the paper.  They need `ℙ` to actually be a probability measure
(on a trivial measure space every sequence is `o_P(1)`). -/

section Nondegenerate

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

/-- If `X` exceeds `δ` *everywhere* along a cofinal set of indices, it is not `o_P(1)`. -/
theorem not_isLittleOP_of_frequently {X : ℕ → Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ N, ∃ n ≥ N, ∀ ω, δ < ‖X n ω‖) : ¬ IsLittleOP X := by
  intro hX
  obtain ⟨N, hN⟩ := hX δ hδ (1 / 2) (ENNReal.half_pos one_ne_zero)
  obtain ⟨n, hn, hall⟩ := h N
  have hset : {ω : Ω | δ < ‖X n ω‖} = Set.univ := Set.eq_univ_of_forall hall
  have hle := hN n hn
  rw [hset, measure_univ] at hle
  exact absurd hle (not_le.mpr (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))

/-- **Remark**: `o_P(1)` is not a subring of `O_P(1)`; it is a *proper* ideal,
because the constant sequence `1` does not converge to zero in probability. -/
theorem one_not_mem_oP1 : (1 : OP1 Ω) ∉ oP1 Ω := by
  refine not_isLittleOP_of_frequently (δ := 1 / 2) (by norm_num) (fun N => ⟨N, le_rfl, ?_⟩)
  intro ω; norm_num

theorem oP1_ne_top : oP1 Ω ≠ ⊤ := fun h => one_not_mem_oP1 (h ▸ Submodule.mem_top)

/-- The sequence `1, 0, 1, 0, …`. -/
def alt (Ω : Type*) [MeasureSpace Ω] : ℕ → Ω → ℝ := fun n _ => if n % 2 = 0 then 1 else 0

/-- The sequence `0, 1, 0, 1, …`. -/
def alt' (Ω : Type*) [MeasureSpace Ω] : ℕ → Ω → ℝ := fun n _ => if n % 2 = 0 then 0 else 1

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
theorem alt_isBigOP : IsBigOP (alt Ω) :=
  isBigOP_of_bounded (C := 1) (fun n ω => by unfold alt; split <;> simp)

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
theorem alt'_isBigOP : IsBigOP (alt' Ω) :=
  isBigOP_of_bounded (C := 1) (fun n ω => by unfold alt'; split <;> simp)

theorem alt_not_isLittleOP : ¬ IsLittleOP (alt Ω) := by
  refine not_isLittleOP_of_frequently (δ := 1 / 2) (by norm_num) (fun N => ⟨2 * N, by omega, ?_⟩)
  intro ω
  have h2 : (2 * N) % 2 = 0 := by omega
  simp [alt, h2]
  norm_num

theorem alt'_not_isLittleOP : ¬ IsLittleOP (alt' Ω) := by
  refine not_isLittleOP_of_frequently (δ := 1 / 2) (by norm_num)
    (fun N => ⟨2 * N + 1, by omega, ?_⟩)
  intro ω
  have h2 : (2 * N + 1) % 2 ≠ 0 := by omega
  simp [alt']
  norm_num

/-- **Remark**: `o_P(1)` is not a prime ideal.  Neither `1,0,1,0,…` nor
`0,1,0,1,…` converges to zero in probability, but their product is `0`.
In particular `o_P(1)` is not maximal, so there are ideals strictly between
`o_P(1)` and `O_P(1)`. -/
theorem oP1_not_isPrime : ¬ (oP1 Ω).IsPrime := by
  intro h
  have hmul : (⟨alt Ω, alt_isBigOP⟩ : OP1 Ω) * ⟨alt' Ω, alt'_isBigOP⟩ = 0 := by
    ext n ω
    simp only [Subring.coe_mul, Pi.mul_apply, Subring.coe_zero, Pi.zero_apply, alt, alt']
    split <;> simp
  rcases h.mem_or_mem (hmul ▸ (oP1 Ω).zero_mem) with h1 | h1
  · exact alt_not_isLittleOP h1
  · exact alt'_not_isLittleOP h1

end Nondegenerate


/-! ## `O_P(1)` *is* tightness of the laws

Mathlib has `MeasureTheory.IsTightMeasureSet S`: a *set* of measures `S` is tight
when for every `ε > 0` some compact `K` has `μ Kᶜ ≤ ε` for all `μ ∈ S`.

For a.e.-measurable `X`, tightness of the family of laws of `X` implies
`IsBigOP X` (`isBigOP_of_isTightMeasureSet`), and `IsBigOP X` is characterised by
compact sets (`isBigOP_iff_exists_isCompact`).  The extra `∃ N` is
the statistician's *asymptotic* reading of `O_P(1)`; tightness of the whole
family would also be closed under sums and products, and for real random
variables the two notions agree. -/

section Tightness

/-- **`O_P(1)` in terms of compact sets.**  `X` is `O_P(1)` iff for every `ε > 0`
there is a compact `K ⊆ ℝ` which eventually carries all but `ε` of the mass of `X n`. -/
theorem isBigOP_iff_exists_isCompact {X : ℕ → Ω → ℝ} :
    IsBigOP X ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧
      ∃ N : ℕ, ∀ n ≥ N, ℙ {ω | X n ω ∉ K} ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨M, hM, N, hN⟩ := h ε hε
    refine ⟨Set.Icc (-M) M, isCompact_Icc, N, fun n hn => ?_⟩
    refine le_trans (le_of_eq ?_) (hN n hn)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le, Real.norm_eq_abs, lt_abs]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr (by linarith)
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr h1
      · exact Or.inl (by linarith)
  · intro h ε hε
    obtain ⟨K, hK, N, hN⟩ := h ε hε
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), N, fun n hn => ?_⟩
    refine le_trans (measure_mono ?_) (hN n hn)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hmem
    exact absurd (hC _ hmem) (not_le.mpr (lt_of_le_of_lt (le_max_left C 1) hω))

/-- A tight family of laws gives an `O_P(1)` sequence.  This is the bridge from
Mathlib's `IsTightMeasureSet` to the stochastic order symbol. -/
theorem isBigOP_of_isTightMeasureSet {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) ℙ)
    (h : IsTightMeasureSet {μ : Measure ℝ | ∃ n, μ = Measure.map (X n) ℙ}) : IsBigOP X := by
  rw [isBigOP_iff_exists_isCompact]
  intro ε hε
  obtain ⟨K, hK, hKle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h ε hε
  refine ⟨K, hK, 0, fun n _ => ?_⟩
  have := hKle (Measure.map (X n) ℙ) ⟨n, rfl⟩
  rwa [Measure.map_apply_of_aemeasurable (hX n) hK.isClosed.measurableSet.compl] at this

end Tightness

/-! ## Convergence in distribution implies `O_P(1)`

With Mathlib's central limit theorem this turns the CLT hypothesis of the
M-estimator theorem into a *derived* fact: anything converging in distribution is
stochastically bounded. -/

section InDistribution

/-- **Convergence in distribution implies `O_P(1)`.**  A weakly convergent sequence
of laws on `ℝ`, together with its limit, has compact closure in the space of
probability measures, hence is tight by Prokhorov.  With Mathlib's central limit
theorem this discharges the `O_P(1)` hypothesis on an empirical process. -/
theorem IsBigOP.of_tendstoInDistribution [IsProbabilityMeasure (ℙ : Measure Ω)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ => (ℙ : Measure Ω)) μ') : IsBigOP X := by
  set μ : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨Measure.map (X n) ℙ, Measure.isProbabilityMeasure_map (h.forall_aemeasurable n)⟩ with hμ
  set μlim : ProbabilityMeasure ℝ :=
    ⟨Measure.map Z μ', Measure.isProbabilityMeasure_map h.aemeasurable_limit⟩ with hμlim
  have hcpt : IsCompact (insert μlim (Set.range μ)) := h.tendsto.isCompact_insert_range
  have hclos : IsCompact (closure (insert μlim (Set.range μ))) := by
    rw [hcpt.isClosed.closure_eq]; exact hcpt
  have htight := isTightMeasureSet_of_isCompact_closure hclos
  refine isBigOP_of_isTightMeasureSet (fun n => h.forall_aemeasurable n) ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hK, hKle⟩ := htight ε hε
  refine ⟨K, hK, ?_⟩
  rintro ν ⟨n, rfl⟩
  exact hKle (Measure.map (X n) ℙ) ⟨μ n, Set.mem_insert_of_mem _ ⟨n, rfl⟩, rfl⟩

end InDistribution

/-! ## Bridge to Mathlib: convergence in probability, and the law of large numbers -/

section LLN

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
/-- `o_P(1)` is Mathlib's convergence in measure: if `Xₙ → g` in probability then
`Xₙ - g ∈ o_P(1)`. -/
theorem isLittleOP_sub_of_tendstoInMeasure {X : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoInMeasure ℙ X atTop g) : IsLittleOP (fun n ω => X n ω - g ω) := by
  intro δ hδ ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendstoInMeasure_iff_norm.1 h) δ hδ).eventually_lt_const hε)
  refine ⟨N, fun n hn => ?_⟩
  refine le_trans (measure_mono ?_) (hN n hn).le
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **The weak law of large numbers, in ring form.**  For an i.i.d. integrable
sample, the centred sample average is `o_P(1)`, i.e. an element of the ideal `I`. -/
theorem isLittleOP_average_sub_expectation (X : ℕ → Ω → ℝ)
    (hint : Integrable (X 0) ℙ)
    (hindep : Pairwise ((IndepFun · · ℙ) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) ℙ ℙ) :
    IsLittleOP (fun n ω => (∑ i ∈ range n, X i ω) / n - ℙ[X 0]) := by
  refine isLittleOP_sub_of_tendstoInMeasure (g := fun _ => ℙ[X 0]) ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (strong_law_ae_real X hint hindep hident)
  have hsum : AEStronglyMeasurable (fun ω => ∑ i ∈ range n, X i ω) ℙ := by
    have h0 : (fun ω => ∑ i ∈ range n, X i ω) = (∑ i ∈ range n, X i : Ω → ℝ) := by
      funext ω; exact (Finset.sum_apply ω (range n) X).symm
    rw [h0]
    exact aestronglyMeasurable_sum (μ := (ℙ : Measure Ω)) (range n)
      (fun i _ => (hident i).aemeasurable_fst.aestronglyMeasurable)
  exact hsum.mul_const _

end LLN

end Stochastic
