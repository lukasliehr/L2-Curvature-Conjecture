import Curvature.Heat.Scale.Power
import Curvature.Interpolation

/-!
# Attainment in the quadratic resolvent problem

Lemma 49.3(1). The unknown is the preimage in H. Completing
the square there avoids ever applying an unbounded inverse to
a vector outside its domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

private theorem orthogonal_cost {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {x y : H} (h : A (x - A y) = (t^2:ℝ) • y) (z : H) :
    ‖x - A y‖^2 + t^2 * ‖y‖^2 ≤ ‖x - A z‖^2 + t^2 * ‖z‖^2 := by
  let k := z-y
  have he : ⟪x-A y,A k⟫_ℂ = (t^2:ℝ) • ⟪y,k⟫_ℂ := by
    rw [← A.adjoint_inner_left,ha.adjoint_eq,h]
    exact inner_smul_real_left y k _
  have hv : z = y + k := by dsimp [k]; abel
  rw [hv,map_add,← sub_sub,norm_sub_sq (𝕜 := ℂ) (x-A y) (A k),he,
    norm_add_sq (𝕜 := ℂ) y k]
  rw [RCLike.smul_re]
  nlinarith only [sq_nonneg ‖A k‖,mul_nonneg (sq_nonneg t) (sq_nonneg ‖k‖)]

private theorem cost_pairing {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {x y : H} (h : A (x - A y) = (t^2:ℝ) • y) :
    ⟪x,x - A y⟫_ℂ = (↑(‖x - A y‖^2 + t^2 * ‖y‖^2) : ℂ) := by
  let z := x - A y
  have he : ⟪A y,z⟫_ℂ = (t^2:ℝ) • ⟪y,y⟫_ℂ := by
    rw [← A.adjoint_inner_right,ha.adjoint_eq,show A z = _ from h]
    exact inner_smul_real_right y y _
  calc
    _ = ⟪z+A y,z⟫_ℂ := by rw [show z+A y = x from sub_add_cancel _ _]
    _ = _ := by
      rw [inner_add_left,he,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
      rw [Complex.real_smul]
      push_cast
      rfl

def inverseSymbol (ht : 0 < t) : C(Y,ℝ) :=
  ⟨fun y => ((y:ℝ)+t^2)⁻¹,(continuous_subtype_val.add continuous_const).inv₀
    (fun y => (add_pos_of_nonneg_of_pos y.property.1 (sq_pos_of_pos ht)).ne')⟩

def residual (ht : 0 < t) := (t^2:ℝ) • inverseSymbol ht

theorem residual_apply (ht : 0 < t) (y : Y) :
    residual ht y = t^2 / ((y:ℝ)+t^2) := (div_eq_mul_inv ..).symm

theorem continuous_residual :
    Continuous (fun t : Ioi (0:ℝ) => residual t.property) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Ioi (0:ℝ) × Y => p.1.val^2 * (p.2.val+p.1.val^2)⁻¹)
  exact (by fun_prop : Continuous (fun p : Ioi (0:ℝ) × Y => p.1.val^2)).mul
    ((by fun_prop : Continuous (fun p : Ioi (0:ℝ) × Y => p.2.val+p.1.val^2)).inv₀
      (fun p => (add_pos_of_nonneg_of_pos p.2.property.1 (sq_pos_of_pos p.1.property)).ne'))

def regularized (ht : 0 < t) := hR.calculus (inverseSymbol ht)

theorem inverse_formula (ht : 0 < t) :
    (R + (t^2 : ℝ) • (1 : H →L[ℂ] H)) * regularized hR ht = 1 ∧
    regularized hR ht * (R + (t^2 : ℝ) • (1 : H →L[ℂ] H)) = 1 := by
  have he : (coord + (t^2:ℝ) • (1 : C(Y,ℝ))) * inverseSymbol ht = 1 := by
    ext y
    change ((y:ℝ)+t^2*1)*((y:ℝ)+t^2)⁻¹ = 1
    rw [mul_one,mul_inv_cancel₀ (add_pos_of_nonneg_of_pos y.property.1 (sq_pos_of_pos ht)).ne']
  have he' := (mul_comm _ _).trans he
  constructor
  · simpa only [regularized,map_mul,map_add,map_smul,hR.calculus_coord,map_one] using congrArg hR.calculus he
  · simpa only [regularized,map_mul,map_add,map_smul,hR.calculus_coord,map_one] using congrArg hR.calculus he'

def minimizer (ht : 0 < t) (x : H) := power hR (1/2) (regularized hR ht x)

theorem min_image (ht : 0 < t) (x : H) :
    power hR (1/2) (minimizer hR ht x) = R (regularized hR ht x) :=
  DFunLike.congr_fun (power_half hR) (regularized hR ht x)

theorem remainder (ht : 0 < t) (x : H) :
    x - power hR (1/2) (minimizer hR ht x) = hR.calculus (residual ht) x := by
  have he := DFunLike.congr_fun (inverse_formula hR ht).1 x
  change R (regularized hR ht x) + (t^2:ℝ) • regularized hR ht x = x at he
  rw [min_image,residual,map_smul]
  exact sub_eq_of_eq_add' he.symm

theorem equation (ht : 0 < t) (x : H) :
    power hR (1/2) (x - power hR (1/2) (minimizer hR ht x)) =
      (t^2:ℝ) • minimizer hR ht x := by
  rw [remainder,residual,map_smul]
  exact (power hR (1/2)).map_smul_of_tower _ _

include hi
theorem minimum (ht : 0 < t) (x : H) :
    (pair hR hi).K t x ^ 2 =
      ‖x - R (regularized hR ht x)‖^2 + t^2 * ‖minimizer hR ht x‖^2 := by
  rw [← min_image hR ht x]
  apply (pair hR hi).K_sq_minimum (mem_total hR hi x) ht
  · exact sub_add_cancel _ _
  intro u v he
  change u + power hR (1/2) v = x at he
  rw [show u = x - power hR (1/2) v from eq_sub_of_add_eq he]
  exact orthogonal_cost (power_symm hR _) (equation hR ht x) v

theorem K_pairing (ht : 0 < t) (x : H) :
    ⟪x,hR.calculus (residual ht) x⟫_ℂ = (↑((pair hR hi).K t x ^ 2) : ℂ) := by
  rw [minimum hR hi ht,← min_image hR ht,← remainder hR ht]
  exact cost_pairing (power_symm hR _) (equation hR ht x)

theorem continuous_minimum (x : H) :
    ContinuousOn (fun t => (pair hR hi).K t x ^ 2) (Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  have hc := (operatorPair x x).continuous.comp
    (hR.calculusCLM.continuous.comp continuous_residual)
  apply (Complex.continuous_re.comp hc).congr
  intro t
  exact congrArg Complex.re (K_pairing hR hi t.property x)

end Curvature.Heat.Scale
