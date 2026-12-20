import Curvature.Extension.Classical.Residual.Size
import Curvature.Extension.Classical.Residual.Regular
import Curvature.Extension.Classical.Products

/-!
# Inverting the metric in the ordered Sobolev space

The product is defined on all nine entries. The fixed point equation
is solved once on the ball in the full matrix space. Its continuous
representative gives a right inverse at every point.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted

abbrev inputSpace : NormedSpace ℝ Input := inferInstance
abbrev correctionReal : NormedSpace ℝ Correction := inferInstance
abbrev pairReal : NormedSpace ℝ P := inferInstance
abbrev sourceReal : NormedSpace ℝ Y := inferInstance

attribute [local instance] inputSpace correctionReal pairReal sourceReal

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def mapA (L : E →L[ℝ] F) : A E →L[ℝ] A F := mapField (orderedLayout 2) (-1/2) L
def mapT (L : E →L[ℝ] F) : T E →L[ℝ] T F := mapField (orderedLayout 1) (-3/2) L
def mapZ (L : E →L[ℝ] F) : Z E →L[ℝ] Z F := mapField (orderedLayout 0) (-5/2) L

theorem mapA_rep (L : E →L[ℝ] F) (u : A E) :
    (mapA L u).representative = fun x => L (u.representative x) := by
  apply A.representative_unique _ (L.continuous.comp u.continuous_representative)
  exact (u.representative_ae.fun_comp L).trans (on_volume (mapField_repr L u)).symm

theorem mapT_rep (L : E →L[ℝ] F) (u : T E) :
    (mapT L u).repr =ᵐ[volume] fun x => L (u.repr x) :=
  on_volume (mapField_repr L u)

theorem mapZ_rep (L : E →L[ℝ] F) (u : Z E) :
    (mapZ L u).repr =ᵐ[volume] fun x => L (u.repr x) :=
  on_volume (mapField_repr L u)

theorem A_zero :
    (0 : A E).representative = 0 :=
  A.representative_unique _ continuous_zero (repr_zero _ _ _).symm

end

def matrixMul : MatArray →L[ℝ] MatArray →L[ℝ] MatArray :=
  let b := LinearMap.mk₂ ℝ
    (fun u v : MatArray => entries.symm (entries u * entries v))
    (fun _ _ _ => by rw [map_add, add_mul, map_add])
    (fun _ _ _ => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add])
    (fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

theorem entries_matrixMul (u v : MatArray) :
    entries (matrixMul u v) = entries u * entries v :=
  entries.apply_symm_apply _

def matrixProduct : A MatArray →L[ℝ] A MatArray →L[ℝ] A MatArray := mulAA matrixMul

private theorem solution_base {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] (R : D →L[ℝ] D →L[ℝ] D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ supConstant * r ≤ 1 / 2 ∧
      ∃ U : D → D, Regular r U ∧ ∀ u ∈ ball (0 : D) r,
        U u + u + R u (U u) = 0 ∧ ‖U u‖ ≤ 2 * ‖u‖ := by
  let r := 1 / (2 * (supConstant + ‖R‖))
  have hs := supConstant_ge_one
  have hn := norm_nonneg R
  have h₀ := supConstant_pos
  have hr : 0 < r := by unfold r; positivity
  have ht : (supConstant + ‖R‖) * r = 1/2 := by
    unfold r
    field_simp
  have ha (c : ℝ) (hc : c ≤ supConstant + ‖R‖) :=
    (mul_le_mul_of_nonneg_right hc hr.le).trans_eq ht
  have hhalf : r ≤ 1 / 2 := by simpa using ha 1 (by linarith)
  obtain ⟨U, hU, he, hj⟩ := Hilbert.bilinear_inverse R hr hhalf (ha _ (by linarith))
  choose C hC using hj
  refine ⟨r, hr, hhalf, ha _ (by linarith), U, ⟨hU, ⟨C, hC⟩, ?_⟩, he⟩
  have hz := (he 0 (mem_ball_self hr)).2
  simpa only [norm_zero, mul_zero, norm_le_zero_iff] using hz

def τ : ℝ := Classical.choose (solution_base matrixProduct)

theorem τ_pos : 0 < τ := (Classical.choose_spec (solution_base matrixProduct)).1

theorem τ_bounds : τ ≤ 1 / 2 ∧ supConstant * τ ≤ 1 / 2 :=
  ⟨(Classical.choose_spec (solution_base matrixProduct)).2.1,
    (Classical.choose_spec (solution_base matrixProduct)).2.2.1⟩

theorem elliptic {y : Input} (hy : y ∈ ball (0 : Input) τ) :
    Elliptic (metricField y.fst y.snd) := metric_elliptic τ_bounds.2 hy

private theorem solution : ∃ U : A MatArray → A MatArray,
    Regular τ U ∧ ∀ u ∈ ball (0 : A MatArray) τ,
      U u + u + matrixProduct u (U u) = 0 ∧ ‖U u‖ ≤ 2 * ‖u‖ :=
  (Classical.choose_spec (solution_base matrixProduct)).2.2.2

def invChange : A MatArray → A MatArray := Classical.choose solution

theorem regular_invChange : Regular τ invChange := (Classical.choose_spec solution).1

theorem invChange_eq (u : A MatArray) (hu : u ∈ ball (0 : A MatArray) τ) :
    invChange u + u + matrixProduct u (invChange u) = 0 ∧ ‖invChange u‖ ≤ 2 * ‖u‖ :=
  (Classical.choose_spec solution).2 _ hu

theorem invChange_rep (u : A MatArray) (hu : u ∈ ball (0 : A MatArray) τ) (x : X) :
    (1 + entries (u.representative x))⁻¹ = 1 + entries ((invChange u).representative x) := by
  have he := congrArg (fun v : A MatArray => v.representative x) (invChange_eq u hu).1
  simp only [A.representative_add, Pi.add_apply, matrixProduct, mulAA_representative,
    A_zero, Pi.zero_apply] at he
  have he' := congrArg entries he
  rw [map_add, map_add, entries_matrixMul, map_zero] at he'
  apply Matrix.inv_eq_right_inv
  rw [add_mul, one_mul, mul_add, mul_one]
  rw [← add_assoc, add_assoc 1, add_assoc 1, he', add_zero]

def full : Input →L[ℝ] A MatArray := (mapA Sym.subtypeL).comp h

private theorem norm_mapA_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (hl : ‖L‖ ≤ 1) (u : A E) :
    ‖mapA L u‖ ≤ ‖u‖ := by
  have hm : ‖mapA L‖ ≤ 1 := (norm_mapField _ _ L).trans hl
  exact ((mapA L).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hm)

theorem norm_full (y : Input) : ‖full y‖ ≤ ‖y‖ :=
  (norm_mapA_apply Sym.subtypeL Sym.norm_subtypeL_le (h y)).trans (norm_h y)

theorem full_mem : MapsTo full (ball (0 : Input) τ) (ball (0 : A MatArray) τ) := by
  intro y hy
  rw [mem_ball, dist_zero_right] at hy ⊢
  exact (norm_full y).trans_lt hy

def inverse (y : Input) := invChange (full y)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 700000 in
theorem regular_inverse : Regular τ inverse :=
  regular_invChange.comp (Regular.linear (E := Input) (F := A MatArray) τ full) full_mem

theorem inverse_norm {y : Input} (hy : y ∈ ball (0 : Input) τ) : ‖inverse y‖ ≤ 2 * ‖y‖ :=
  (invChange_eq _ (full_mem hy)).2.trans (mul_le_mul_of_nonneg_left (norm_full y) (by norm_num))

theorem metric_entries_eq (q : Sym) :
    entries (eSym + q).val = 1 + entries q.val := by
  change entries (e + q.val) = _
  rw [map_add, entries_e]

theorem metric_eq (y : Input) (x : X) :
    metric y.fst y.snd x = 1 + entries ((full y).representative x) := by
  have he : (full y).representative x = ((h y).representative x).val :=
    congrFun (mapA_rep Sym.subtypeL (h y)) x
  exact (congrArg (fun q : Sym => entries q.val) (metricField_eq y x)).trans
    ((metric_entries_eq _).trans (congrArg (fun a => 1 + entries a) he.symm))

theorem inverse_eq {y : Input} (hy : y ∈ ball (0 : Input) τ) (x : X) :
    (metric y.fst y.snd x)⁻¹ = 1 + entries ((inverse y).representative x) := by
  rw [metric_eq]
  exact invChange_rep _ (full_mem hy) x

theorem inverse_symmetric {y : Input} (hy : y ∈ ball (0 : Input) τ) (x : X) :
    (inverse y).representative x ∈ Sym := by
  have hs : (metric y.fst y.snd x).IsSymm :=
    (mem_Sym _).mp (metricField y.fst y.snd x).property
  have hi := hs.inv
  rw [inverse_eq hy x] at hi
  apply (mem_Sym _).mpr
  exact Matrix.IsSymm.ext fun i j => by
    have h := hi.apply j i
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.isSymm_one.apply j i] at h
    exact (add_left_cancel h).symm

end Curvature.Extension.Classical.Residual
