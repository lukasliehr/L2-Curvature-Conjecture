import Curvature.Strategy.Arrays
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Schematic products

Item (N3) of `st:strategyoftheproof:setting`. A schematic product has finite component
index sets and one array of real coefficients per output entry, both chosen before the
factors. Its array norm is at most the absolute coefficient sum times the product of the
array norms. A type is the space spanned by the products of entries of its factors. Sums,
products and powers of types are the operations of submodules of the function algebra.
-/

open Module Set
open scoped LaurentPolynomial Manifold
noncomputable section

namespace Curvature.Strategy

open DivCurl (arrayNorm)

section Arrays

variable {k : ℕ} {κ : Fin k → Type*} [∀ i, Fintype (κ i)] {o : Type*}

/-- One expansion with real coefficients for each output entry. -/
def schematic (c : o → (∀ i, κ i) → ℝ) (U : ∀ i, κ i → ℝ) (l : o) : ℝ :=
  ∑ f, c l f * ∏ i, U i (f i)

theorem entry_le_norm {ι : Type*} [Fintype ι] (u : ι → ℝ) (a : ι) : |u a| ≤ arrayNorm u := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => u a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem norm_le_sum {ι : Type*} [Fintype ι] (u : ι → ℝ) : arrayNorm u ≤ ∑ a, |u a| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg fun a (_ : a ∈ Finset.univ) =>
    abs_nonneg (u a)

/-- The absolute coefficient sum bounds a schematic product by the product of the factors. -/
theorem schematic_le [Fintype o] (c : o → (∀ i, κ i) → ℝ) (U : ∀ i, κ i → ℝ) :
    arrayNorm (schematic c U) ≤ (∑ l, ∑ f, |c l f|) * ∏ i, arrayNorm (U i) := by
  refine (norm_le_sum _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    fun i _ => entry_le_norm (U i) (f i)) (abs_nonneg _)

/-- The value of a Laurent polynomial at a lapse. -/
def lapseValue (P : ℝ[T;T⁻¹]) (x : ℝ) : ℝ := P.coeff.sum fun j a => a * x ^ j

theorem lapseValue_le (P : ℝ[T;T⁻¹]) {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc δ δ⁻¹) :
    |lapseValue P x| ≤ P.coeff.sum fun j a => |a| * δ⁻¹ ^ j.natAbs := by
  have hp : 0 < x := hδ.trans_le hx.1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_pos (zpow_pos hp j)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases Int.natAbs_eq j with h | h
  · conv_lhs => rw [h,zpow_natCast]
    exact pow_le_pow_left₀ hp.le hx.2 _
  · conv_lhs => rw [h,zpow_neg,zpow_natCast,← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ hδ hx.1) _

/-- A schematic product with a Laurent polynomial of the lapse in front of each product. -/
def lapseSchematic (c : o → (∀ i, κ i) → ℝ[T;T⁻¹]) (x : ℝ) (U : ∀ i, κ i → ℝ) : o → ℝ :=
  schematic (fun l f => lapseValue (c l f) x) U

theorem lapseSchematic_le [Fintype o] (c : o → (∀ i, κ i) → ℝ[T;T⁻¹]) {δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Icc δ δ⁻¹) (U : ∀ i, κ i → ℝ) :
    arrayNorm (lapseSchematic c x U) ≤
      (∑ l, ∑ f, (c l f).coeff.sum fun j a => |a| * δ⁻¹ ^ j.natAbs) * ∏ i, arrayNorm (U i) :=
  (schematic_le _ _).trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lapseValue_le _ hδ hx)
    (Finset.prod_nonneg fun _ _ => DivCurl.arrayNorm_nonneg _))

end Arrays

section Types

variable {M : Type*} {k : ℕ} {κ : Fin k → Type*} [∀ i, Fintype (κ i)]

/-- The type of a schematic product of the given factors. -/
def typ (U : ∀ i, κ i → M → ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ (range fun f : ∀ i, κ i => fun p => ∏ i, U i (f i) p)

theorem mem_typ {U : ∀ i, κ i → M → ℝ} {F : M → ℝ} :
    F ∈ typ U ↔ ∃ c : (∀ i, κ i) → ℝ, ∀ p,
      F p = schematic (fun _ : Unit => c) (fun i a => U i a p) () := by
  rw [typ,Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ⟨fun h p => ?_,fun h => funext fun p => ?_⟩
  · rw [← h,Finset.sum_apply]
    rfl
  · rw [h p,Finset.sum_apply]
    rfl

/-- The same type with powers of the lapse as coefficients. -/
def lapseTyp (n : M → ℝ) (U : ∀ i, κ i → M → ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ (range fun a : ℤ × (∀ i, κ i) => fun p => n p ^ a.1 * ∏ i, U i (a.2 i) p)

/-- A sum of types adds one member of each. -/
theorem mem_sum {P Q : Submodule ℝ (M → ℝ)} {F : M → ℝ} :
    F ∈ P ⊔ Q ↔ ∃ G ∈ P, ∃ H ∈ Q, G + H = F := Submodule.mem_sup

/-- Products of types distribute over sums. -/
theorem mul_sum (P Q R : Submodule ℝ (M → ℝ)) : P * (Q ⊔ R) = P * Q ⊔ P * R :=
  Submodule.mul_sup P Q R

/-- Equality of arrays modulo a type. -/
def Modulo {o : Type*} (P : Submodule ℝ (M → ℝ)) (F G : o → M → ℝ) : Prop :=
  ∀ l, F l - G l ∈ P

end Types

/-- The differentiated type: one scalar of the type for each spatial direction, with its whole
derivative in that direction. -/
def Slab.partialTyp (S : Slab) (P : Submodule ℝ (S.M → ℝ)) : Set (S.M → ℝ) :=
  {F | ∃ G : Fin 3 → S.M → ℝ, (∀ l, G l ∈ P) ∧ ∀ p, F p = ∑ l, S.d l.succ (G l) p}

/-- The scalar wave operator is the trace of the spacetime Hessian. -/
def Slab.box (S : Slab) : (S.M → ℝ) → S.M → ℝ := S.setting.box

/-- The wave operator on one-forms is the trace of the second covariant derivative. -/
def Slab.boxOne (S : Slab) : (∀ p : S.M, Dual ℝ (TangentSpace (𝓡∂ 4) p)) →
    ∀ p : S.M, TangentSpace (𝓡∂ 4) p → ℝ := S.setting.boxOne

end Curvature.Strategy
