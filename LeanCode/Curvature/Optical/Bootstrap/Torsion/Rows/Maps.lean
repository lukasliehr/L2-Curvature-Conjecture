import Curvature.Optical.Massive.Correction.Bilinear.Read

/-!
# The scalar pair and its real contractions

In `st:fd112-2:torsion` the two inputs to the last contraction
are ordered as the differential of the lapse and the torsion.
For the second forms, exchanging the two columns in that contraction
gives the negative sign on the wedge. Summing the column estimates
by Cauchy–Schwarz even gives the bound one half on the full lists.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X)
open Sharp.Frame (ListSpace Word)
open Massive.Correction.Bilinear (One Two read read_apply norm_read)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def reflect : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 ![-x 0,x 1]
    map_add' x y := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [add_comm]
    map_smul' c x := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp }

def massSlot : ℝ →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun a := WithLp.toLp 2 ![a,0]
    map_add' a b := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    map_smul' c a := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp }

theorem reflect_zero (x : X) : reflect x 0 = -x 0 := rfl
theorem reflect_one (x : X) : reflect x 1 = x 1 := rfl
theorem massSlot_zero (a : ℝ) : massSlot a 0 = a := rfl
theorem massSlot_one (a : ℝ) : massSlot a 1 = 0 := rfl

theorem reflect_norm (x : X) : ‖reflect x‖ = ‖x‖ := by
  simp only [PiLp.norm_eq_of_L2,Fin.sum_univ_two,reflect_zero,reflect_one,norm_neg]

theorem massSlot_norm (a : ℝ) : ‖massSlot a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,massSlot_zero,massSlot_one]

theorem reflect_le : ‖reflect‖ ≤ 1 :=
  reflect.opNorm_le_bound zero_le_one fun x => by rw [reflect_norm,one_mul]

theorem massSlot_le : ‖massSlot‖ ≤ 1 :=
  massSlot.opNorm_le_bound zero_le_one fun a => by rw [massSlot_norm,one_mul]

private def pair (p q : One) : X :=
  WithLp.toLp 2 ![∑ i, p ![i] * q ![i],p ![0] * q ![1] - p ![1] * q ![0]]

private theorem pair_norm (p q : One) : ‖pair p q‖ = ‖p‖ * ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_read p,← norm_read q,mul_pow]
  simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,pair,read_apply,Real.norm_eq_abs]
  ring

def covectors : One →L[ℝ] One →L[ℝ] X :=
  let B : One →ₗ[ℝ] One →ₗ[ℝ] X := LinearMap.mk₂ ℝ pair
    (fun p q r => by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [pair,Fin.sum_univ_two] <;> ring)
    (fun c q r => by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [pair,Fin.sum_univ_two] <;> ring)
    (fun p q r => by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [pair,Fin.sum_univ_two] <;> ring)
    (fun c q r => by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [pair,Fin.sum_univ_two] <;> ring)
  B.mkContinuous₂ 1 fun p q => by
    change ‖pair p q‖ ≤ _
    rw [pair_norm,one_mul]

theorem covectors_zero (p q : One) : covectors p q 0 = ∑ i, p ![i] * q ![i] := rfl

theorem covectors_one (p q : One) :
    covectors p q 1 = p ![0] * q ![1] - p ![1] * q ![0] := rfl

theorem covectors_norm (p q : One) : ‖covectors p q‖ = ‖p‖ * ‖q‖ := pair_norm p q

theorem covectors_le : ‖covectors‖ ≤ 1 :=
  covectors.opNorm_le_bound₂ zero_le_one fun p q => by rw [covectors_norm,one_mul]

def square : One →L[ℝ] One →L[ℝ] X :=
  ((ContinuousLinearMap.compL ℝ _ _ _) (-massSlot.comp (EuclideanSpace.proj 0))).comp covectors

theorem square_zero (p q : One) : square p q 0 = -(∑ i, p ![i] * q ![i]) := rfl

theorem square_one (p q : One) : square p q 1 = 0 := by
  change -(0 : ℝ) = 0
  exact neg_zero

theorem square_le : ‖square‖ ≤ 1 := by
  apply square.opNorm_le_bound₂ zero_le_one
  intro p q
  change ‖-massSlot (covectors p q 0)‖ ≤ _
  rw [norm_neg,massSlot_norm,one_mul,← covectors_norm]
  exact PiLp.norm_apply_le (covectors p q) 0

def column (j : Fin 2) : Two →L[ℝ] One :=
  LinearMap.toContinuousLinearMap {
    toFun F := WithLp.toLp 2 fun w => F ![w 0,j]
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem column_apply (j : Fin 2) (F : Two) (i : Fin 2) : column j F ![i] = F ![i,j] := rfl

theorem columns_sq (F : Two) : ∑ j, ‖column j F‖ ^ 2 = ‖F‖ ^ 2 := by
  let e : Fin 2 × Fin 2 ≃ Word 2 :=
    ⟨fun p => ![p.2,p.1],fun w => (w 1,w 0),fun _ => rfl,fun _ => by
      funext i
      fin_cases i <;> rfl⟩
  have he := e.sum_comp (fun w => ‖F w‖ ^ 2)
  rw [Fintype.sum_prod_type] at he
  simp only [← norm_read (column _ F),PiLp.norm_sq_eq_of_L2,read_apply,column_apply]
  exact he

def forms : Two →L[ℝ] Two →L[ℝ] X :=
  (1/2 : ℝ) • ∑ j, covectors.flip.bilinearComp (column j) (column j)

theorem forms_apply (F G : Two) :
    forms F G = (1/2 : ℝ) • ∑ j, covectors (column j G) (column j F) := by
  simp only [forms,smul_apply,sum_apply,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.flip_apply]

theorem forms_zero (F G : Two) :
    forms F G 0 = (∑ i, ∑ j, F ![i,j] * G ![i,j]) / 2 := by
  rw [forms_apply]
  simp only [PiLp.smul_apply,PiLp.add_apply,covectors_zero,column_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem forms_one (F G : Two) :
    forms F G 1 = -(∑ j, (F ![0,j] * G ![1,j] - F ![1,j] * G ![0,j])) / 2 := by
  rw [forms_apply]
  simp only [PiLp.smul_apply,PiLp.add_apply,covectors_one,column_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem forms_le : ‖forms‖ ≤ 1/2 := by
  apply forms.opNorm_le_bound₂ (by norm_num)
  intro F G
  rw [forms_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  simp only [covectors_norm]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖column j G‖)
    (fun j => ‖column j F‖)
  rwa [columns_sq,columns_sq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),
    mul_comm ‖G‖] at h

end Curvature.Optical.Bootstrap.Torsion
