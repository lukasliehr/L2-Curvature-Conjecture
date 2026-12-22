import Curvature.Geometry.Optical.Trace
import Curvature.Tensor.WeightedContractions.Trace
import Curvature.Tensor.OneForm

/-!
# Section curl slot conventions

Definition `st:alignment:curl-defs`. The alternating difference is in
the last two slots. In the covariant derivative the new direction is
the first slot, so a transposition precedes this difference.
-/

open Module
noncomputable section

namespace Curvature.Optical.SectionCurl
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Unnormalized alternation in slots two and three. -/
def alt (C : Tensor V 0 3) : Tensor V 0 3 := C - permute (Equiv.swap 1 2) C

def T (γ : LinearMap.BilinForm ℝ V) (w : Tensor V 0 1) : Tensor V 0 3 :=
  alt (product (ofBilinear γ) w)

/-- Feed the section derivative to this operation with the direction first. -/
def curlSlots (C : Tensor V 0 3) : Tensor V 0 3 := alt (permute (Equiv.swap 0 1) C)

def tau (L : V ≃ₗ[ℝ] Dual ℝ V) (χ : Tensor V 0 2) : ℝ :=
  scalarEquiv V (tracePair L χ)

def K (n : ℝ) (χ : Tensor V 0 2) : Tensor V 0 2 := n • χ

/-- Contract the second slot of χ with the one-form by the inverse metric. -/
def dot (L : V ≃ₗ[ℝ] Dual ℝ V) (χ : Tensor V 0 2) (w : Tensor V 0 1) : Tensor V 0 1 :=
  tracePair L (permute ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) (product χ w))

theorem alt_apply (C : Tensor V 0 3) (a b c : V) :
    value (alt C) ![a,b,c] = value C ![a,b,c] - value C ![a,c,b] := by
  simp only [value,← covariant_apply,alt,map_sub,permute_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem curlSlots_apply (C : Tensor V 0 3) (a b c : V) :
    value (curlSlots C) ![a,b,c] = value C ![b,a,c] - value C ![c,a,b] := by
  rw [curlSlots,alt_apply]
  simp only [value,← covariant_apply,permute_apply]
  congr 2 <;> funext i <;> fin_cases i <;> rfl

theorem K_apply (n : ℝ) (χ : Tensor V 0 2) (a b : V) :
    bilinear (K n χ) a b = n * bilinear χ a b := by
  simp only [bilinear_apply,K,value,map_smul,smul_eq_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ V)

private theorem component_three (C : Tensor V 0 3) (a b c : ι) :
    components e 0 3 C (Fin.elim0,![a,b,c]) = value C ![e a,e b,e c] := by
  rw [components_eq_evaluate,← covariant_apply,value,← covariant_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem product_three (χ : Tensor V 0 2) (w : Tensor V 0 1) (a b c : ι) :
    value (product χ w) ![e a,e b,e c] = bilinear χ (e a) (e b) * oneFormEquiv V w (e c) := by
  rw [← component_three e]
  have h := product_components e χ w Fin.elim0 Fin.elim0 ![a,b] ![c]
  rw [show Fin.append (Fin.elim0 : Fin 0 → ι) Fin.elim0 = Fin.elim0 from
    by funext i; exact Fin.elim0 i,show Fin.append ![a,b] ![c] = ![a,b,c] by
      funext i; fin_cases i <;> rfl,oneForm_component] at h
  rw [h,components_eq_evaluate,bilinear_apply,value,← covariant_apply,← covariant_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem T_components (γ : LinearMap.BilinForm ℝ V) (w : Tensor V 0 1) (a b c : ι) :
    value (T γ w) ![e a,e b,e c] =
      γ (e a) (e b) * oneFormEquiv V w (e c) - γ (e a) (e c) * oneFormEquiv V w (e b) := by
  rw [T,alt_apply,product_three,product_three,bilinear_ofBilinear,bilinear_ofBilinear]

variable (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
include hs

theorem tau_components (χ : Tensor V 0 2) :
    tau L χ =
      ∑ b, ∑ c, (Matrix.of fun i j => L (e i) (e j))⁻¹ b c * bilinear χ (e b) (e c) := by
  rw [tau,← scalar_component e _ Fin.elim0 Fin.elim0,tracePair_components L e hs]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [components_eq_evaluate,← covariant_apply,bilinear_apply,value,← covariant_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem dot_components (χ : Tensor V 0 2) (w : Tensor V 0 1) (a : ι) :
    oneFormEquiv V (dot L χ w) (e a) =
      ∑ b, ∑ c, bilinear χ (e a) (e b) * (Matrix.of fun i j => L (e i) (e j))⁻¹ b c *
        oneFormEquiv V w (e c) := by
  have he := oneForm_component e (dot L χ w) Fin.elim0 ![a]
  simp only [Matrix.cons_val_zero] at he
  rw [← he,
    dot,tracePair_components L e hs]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [permute_components,show (Fin.cons b (Fin.cons c ![a])) ∘
    ((Equiv.swap 1 2).trans (Equiv.swap 0 1)).symm = ![a,b,c] by
      funext i; fin_cases i <;> rfl,component_three,product_three]
  ring

end Curvature.Optical.SectionCurl
