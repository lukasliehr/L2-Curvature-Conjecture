import Curvature.Geometry.Bochner.Derivative
import Curvature.Optical.InitialCap.Fields
import Curvature.Optical.InitialCap.Tame

/-!
# Families of operators with half order bounds

For step 1 of Lemma `st:fd096-3:expansion`. The identities for the cap fields are written with
operator valued families. Half order bounds pass through compositions, pullbacks, transposition,
the inverse metric and the Koszul map, and they can be checked on coordinate entries.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {η : ι → ℝ}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Half.congr {f f' : ι → X → E} (h : Half η f) (he : ∀ i y, f' i y = f i y) :
    Half η f' := by
  rwa [show f' = f from funext fun i => funext fun y => he i y]

theorem Coef.congr {f f' : ι → X → E} (h : Coef f) (he : ∀ i y, f' i y = f i y) :
    Coef f' := by
  rwa [show f' = f from funext fun i => funext fun y => he i y]

/-! ## Compositions -/

theorem Coef.comp_op {T : ι → X → F →L[ℝ] G} {S : ι → X → E →L[ℝ] F} (hT : Coef T)
    (hS : Coef S) : Coef (fun i y => (T i y).comp (S i y)) :=
  Coef.bilin (ContinuousLinearMap.compL ℝ E F G) hT hS

/-- Transposition of a bilinear map. -/
def flipL : (E →L[ℝ] F →L[ℝ] G) →L[ℝ] (F →L[ℝ] E →L[ℝ] G) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E F G).toContinuousLinearEquiv.toContinuousLinearMap

theorem flipL_apply (T : E →L[ℝ] F →L[ℝ] G) (v : F) (z : E) : flipL T v z = T z v := rfl

theorem Coef.flip {T : ι → X → E →L[ℝ] F →L[ℝ] G} (h : Coef T) :
    Coef (fun i y => (T i y).flip) :=
  (h.clm (flipL (E := E) (F := F) (G := G))).congr fun _ _ => rfl

theorem Half.flip {T : ι → X → E →L[ℝ] F →L[ℝ] G} (h : Half η T) :
    Half η (fun i y => (T i y).flip) :=
  (h.clm (flipL (E := E) (F := F) (G := G))).congr fun _ _ => rfl

theorem pull_eq (T : Chart.Form F) (S : E →L[ℝ] F) :
    pull T S = ((ContinuousLinearMap.compL ℝ E F ℝ).flip S).comp (T.comp S) := rfl

theorem Coef.pull {T : ι → X → Chart.Form F} {S : ι → X → E →L[ℝ] F} (hT : Coef T)
    (hS : Coef S) : Coef (fun i y => InitialCap.pull (T i y) (S i y)) :=
  (Coef.comp_op (hS.clm (ContinuousLinearMap.compL ℝ E F ℝ).flip) (hT.comp_op hS)).congr
    fun i y => pull_eq (T i y) (S i y)

/-- The rank one operator `v ↦ α v • z`. -/
theorem Coef.rank {α : ι → X → E →L[ℝ] ℝ} {z : ι → X → F} (h : Coef α) (hz : Coef z) :
    Coef (fun i y => (α i y).smulRight (z i y)) :=
  Coef.bilin (ContinuousLinearMap.smulRightL ℝ E F) h hz

/-- The product of two half order scalars with one of them bounded as a coefficient. -/
theorem Half.mul' {s t : ι → X → ℝ} (hs : Half η s) (ht : Coef t) :
    Half η (fun i y => s i y * t i y) :=
  (Half.mul ht hs).congr fun _ _ => mul_comm _ _

/-- The Koszul combination as a linear map of the derivative of the metric. -/
def koszulL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Chart.Lin (Chart.Lin E (Chart.Form E)) (Chart.Lin E (Chart.Form E)) :=
  let f : Chart.Lin (Chart.Lin E (Chart.Form E)) (Chart.Lin E (Chart.Form E)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (Chart.Lin E ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let s : Chart.Lin (Chart.Form E) (Chart.Form E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ (Chart.Lin E (Chart.Form E)) + f -
    (ContinuousLinearMap.compL ℝ E (Chart.Form E) (Chart.Form E) s).comp f)

theorem koszulL_apply (d : Chart.Lin E (Chart.Form E)) : koszulL E d = Chart.koszul d := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Half.comp_op [FiniteDimensional ℝ G] {T : ι → X → F →L[ℝ] G} {S : ι → X → E →L[ℝ] F}
    (hT : Coef T) (hS : Half η S) : Half η (fun i y => (T i y).comp (S i y)) :=
  Half.bilin (ContinuousLinearMap.compL ℝ E F G) hT hS

theorem Half.comp_op' [FiniteDimensional ℝ G] {T : ι → X → F →L[ℝ] G} {S : ι → X → E →L[ℝ] F}
    (hT : Half η T) (hS : Coef S) : Half η (fun i y => (T i y).comp (S i y)) :=
  Half.bilin' (ContinuousLinearMap.compL ℝ E F G) hT hS

theorem Half.pull {T : ι → X → Chart.Form F} {S : ι → X → E →L[ℝ] F} (hT : Half η T)
    (hS : Coef S) : Half η (fun i y => InitialCap.pull (T i y) (S i y)) :=
  (Half.comp_op (hS.clm (ContinuousLinearMap.compL ℝ E F ℝ).flip) (hT.comp_op' hS)).congr
    fun i y => pull_eq (T i y) (S i y)

theorem Half.rank {α : ι → X → E →L[ℝ] ℝ} {z : ι → X → F} (h : Half η α) (hz : Coef z) :
    Half η (fun i y => (α i y).smulRight (z i y)) :=
  Half.bilin' (ContinuousLinearMap.smulRightL ℝ E F) h hz

theorem Half.rank' {α : ι → X → E →L[ℝ] ℝ} {z : ι → X → F} (h : Coef α) (hz : Half η z) :
    Half η (fun i y => (α i y).smulRight (z i y)) :=
  Half.bilin (ContinuousLinearMap.smulRightL ℝ E F) h hz

/-! ## Entries -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An operator on a Euclidean space is determined by its values on the axes. -/
theorem Half.operator {d : ℕ} {T : ι → X → Sobolev.Domain d →L[ℝ] F}
    (h : ∀ j, Half η (fun i y => T i y (axis j))) : Half η T := by
  have hs : Half η (fun i y => ∑ j : Fin d,
      ContinuousLinearMap.smulRightL ℝ (Sobolev.Domain d) F
        (EuclideanSpace.proj j : Sobolev.Domain d →L[ℝ] ℝ) (T i y (axis j))) :=
    Half.sum fun j _ => (h j).clm _
  refine hs.congr fun i y => ContinuousLinearMap.ext fun z => ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis z,map_sum]
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

/-- A form is determined by its values on pairs of axes. -/
theorem Half.form {d e : ℕ} {T : ι → X → Sobolev.Domain d →L[ℝ] Sobolev.Domain e →L[ℝ] ℝ}
    (h : ∀ j k, Half η (fun i y => T i y (axis j) (axis k))) : Half η T :=
  Half.operator fun j => Half.operator fun k => h j k

theorem Half.matrix {d : ℕ} {A : ι → X → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ j k, Half η (fun i y => A i y j k)) : Half η A := by
  have hs : Half η (fun i y => ∑ k : Fin d × Fin d,
      ContinuousLinearMap.toSpanSingleton ℝ (Matrix.single k.1 k.2 (1:ℝ)) (A i y k.1 k.2)) :=
    Half.sum fun k _ => (h k.1 k.2).clm _
  refine hs.congr fun i y => ?_
  rw [Fintype.sum_prod_type]
  refine (Matrix.matrix_eq_sum_single (A i y)).trans (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_)
  rw [ContinuousLinearMap.toSpanSingleton_apply,Matrix.smul_single,smul_eq_mul,mul_one]

/-- The bilinear form of a matrix as a linear map of the matrix. -/
def matrixForm (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Chart.Form (Sobolev.Domain d) :=
  LinearMap.toContinuousLinearMap {
    toFun := RicciCoordinates.form
    map_add' A B := by
      ext v w
      simp only [_root_.add_apply,RicciCoordinates.form_apply,Matrix.add_apply,add_mul,
        Finset.sum_add_distrib]
    map_smul' c A := by
      ext v w
      simp only [_root_.smul_apply,RicciCoordinates.form_apply,Matrix.smul_apply,smul_eq_mul,
        mul_assoc,Finset.mul_sum,RingHom.id_apply] }

theorem matrixForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixForm d A = RicciCoordinates.form A := rfl

/-! ## The connection -/

/-- Christoffel symbols with a coefficient inverse metric. -/
theorem Half.christoffel {R : ι → X → (E →L[ℝ] ℝ) →L[ℝ] E}
    {D : ι → X → Chart.Lin E (Chart.Form E)} (hR : Coef R) (hD : Half η D) :
    Half η (fun i y => (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (R i y)).comp
      (Chart.koszul (D i y))) :=
  Half.comp_op (hR.clm (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)) (hD.clm (koszulL E))

/-- The inverse of a uniformly elliptic family is a coefficient. -/
theorem Coef.inverse {T : ι → X → Chart.Form E} (h : Coef T) {c : ℝ} (hc : 0 < c)
    (hl : ∀ i y v, c * ‖v‖^2 ≤ T i y v v) : Coef (fun i y => (T i y).inverse) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K : Set (Chart.Form E) := {B | ∀ v, c * ‖v‖^2 ≤ B v v}
  let U : Set (Chart.Form E) := Set.range ((↑) : (E ≃L[ℝ] (E →L[ℝ] ℝ)) → (E →L[ℝ] E →L[ℝ] ℝ))
  have hK : IsClosed K := by
    have he : K = ⋂ v, {B : Chart.Form E | c * ‖v‖^2 ≤ B v v} := by
      ext B
      simp only [K,mem_setOf_eq,mem_iInter]
    rw [he]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).continuous
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen
  have hs : K ⊆ U := by
    intro B hB
    have hi : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hb := hB v
      rw [hv,_root_.zero_apply] at hb
      have hz : ‖v‖^2 = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hb hc) (sq_nonneg _)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)
    have hd : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
      rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)),
        Module.finrank_linearMap,Module.finrank_self,mul_one]
    let L := LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hi hd
    exact ⟨L.toContinuousLinearEquiv,ContinuousLinearMap.ext fun v => rfl⟩
  refine Coef.comp_closed (Φ := ContinuousLinearMap.inverse) hK hU hs ?_ h hl
  rintro _ ⟨L,rfl⟩
  exact (contDiffAt_map_inverse L).contDiffWithinAt

end Curvature.Optical.InitialCap
