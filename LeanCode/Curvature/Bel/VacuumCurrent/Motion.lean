import Curvature.Bel.VacuumCurrent.Expression
import Curvature.Measure.Coarea.ConnectionIdentities.Moving

/-!
# Differentiating the Maxwell polynomial on a chart

For `st:fd021-1:vacuum-current`, use one frame parallel to first
order at the chosen point. The moving directions of the curvature
supply all four connection terms.
-/

open Filter Module Set
open scoped Matrix.Norms.Elementwise ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region.Current
open Chart Tensor Coarea.Connection VacuumDivergence

theorem inverse_stationary {P : ℝ → Mat} {M : Mat}
    (h : MatrixJet P M 0) (hm : M.det ≠ 0) :
    ∀ i j, HasDerivAt (fun t => (P t)⁻¹ i j) 0 0 := by
  let L : (Slot → Slot → ℝ) →L[ℝ] Mat :=
    LinearMap.toContinuousLinearMap {
      toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ => fun i j => P t i j) (fun _ _ => 0) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h.deriv i)
  have hd : HasDerivAt P 0 0 := L.hasFDerivAt.comp_hasDerivAt 0 hc
  have hi := (contDiffOn_matrix_inv_elementwise (ι := Slot)).contDiffAt
    ((isOpen_det_ne_zero Slot).mem_nhds (show P 0 ∈ {A | A.det ≠ 0} by rw [h.value]; exact hm))
  have hi' := (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [map_zero] at hi'
  intro i j
  let C : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun A => A i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact C.hasFDerivAt.comp_hasDerivAt 0 hi'

variable (e : Basis Slot ℝ ChartPoint) (G : Metric) (p v : ChartPoint)

def moved (t : ℝ) := (motion (christoffel G p v) t).inverse

def Rpath (t : ℝ) : Components := fun a b c d =>
  let B := moved G p v t
  Chart.curvature G (p + t • v) (fun i : Slot => B (![e a,e b,e c,e d] i))

def Rderiv : Components := fun a b c d => curvatureD G p v (e a) (e b) (e c) (e d)

def Qpath (t : ℝ) : Components :=
  expression (movedGram e G p v t) (movedGram e G p v t)⁻¹ (Rpath e G p v t) (Rpath e G p v t)

theorem Rpath_zero : Rpath e G p v 0 = curvatureArray e G p := by
  funext a b c d
  simp only [Rpath,moved,motion_zero,ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply,zero_smul,add_zero]
  rfl

variable {G p} {U : Set ChartPoint}

theorem Rpath_deriv (hg : IsMetricOn G U) (hp : p ∈ U) (a b c d : Slot) :
    HasDerivAt (fun t => Rpath e G p v t a b c d) (Rderiv e G p v a b c d) 0 := by
  let A := ![e a,e b,e c,e d]
  let L := christoffel G p v
  have H := ((hg.smooth_curvature.contDiffAt
    (hg.isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
  have hv (i : Slot) := (motion_inverse_deriv L).clm_apply (hasDerivAt_const (0:ℝ) (A i))
  have ht := H.hasFDerivAt.continuousMultilinearMap_apply
    (g := fun i t => moved G p v t (A i)) (fun i => (hv i).hasFDerivAt)
  have he := ht.hasDerivAt
  simp only [add_apply,sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,
    zero_smul,add_zero,moved,motion_zero,ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply,map_zero,neg_apply,map_neg,
    Finset.sum_neg_distrib] at he
  change HasDerivAt (fun t => Rpath e G p v t a b c d) _ 0 at he
  convert! he using 1

theorem Qpath_zero (hg : IsMetricOn G U) (hp : p ∈ U) :
    Qpath e G p v 0 = array e G p := by
  rw [Qpath,(gram_stationary e hg hp v).value,Rpath_zero]; rfl

theorem Qpath_deriv (hg : IsMetricOn G U) (hp : p ∈ U)
    (he : Observer.LorentzFrame (G p).toBilinForm e 0) (a b c d : Slot) :
    let F := curvatureArray e G p
    let D := Rderiv e G p v
    HasDerivAt (fun t => Qpath e G p v t a b c d)
      (correctedFrame (part D F) a b c d + correctedFrame (part F D) a b c d) 0 := by
  have hs := gram_stationary e hg hp v
  have hh := expression_derivative hs.deriv
    (inverse_stationary hs (gram_det_ne_zero (hg.invertible p hp) e))
    (Rpath_deriv e v hg hp) (Rpath_deriv e v hg hp) a b c d
  have hm : gram (G p) e = WeylArray.lorentz := by
    ext i j; rw [gram_apply]; exact (he i j).trans (Matrix.diagonal_apply WeylArray.sign i j).symm
  have inv : WeylArray.lorentz⁻¹ = WeylArray.lorentz := by
    apply Matrix.inv_eq_right_inv
    rw [WeylArray.lorentz,Matrix.diagonal_mul_diagonal]
    simp only [← sq,WeylArray.sign_sq,Matrix.diagonal_one]
  have hae (A B : Components) :
      expression WeylArray.lorentz WeylArray.lorentz A B = correctedFrame (part A B) := by
    have hu : paired WeylArray.lorentz A B = part A B := by
      funext i j k l
      simp only [paired,part,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,mul_ite,
        zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [expression,hu]
    funext i j k l
    simp [correct,correctedFrame,tr,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul]
  rw [hs.value,hm,inv,Rpath_zero,hae,hae] at hh
  exact hh

end Curvature.Bel.Region.Current
