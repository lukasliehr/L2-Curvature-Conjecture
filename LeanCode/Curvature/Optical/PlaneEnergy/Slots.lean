import Curvature.Optical.PlaneEnergy
import Curvature.Optical.Planar.Transition
import Curvature.Optical.Transported.Projection
import Curvature.Geometry.Contraction
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Time connection on covariant screen tensors

The derivative in the definition of the first plane energy acts on
all moving vector slots, also at the caps. In a transported optical
chart each differentiated slot can be evaluated on the projected
spacetime extension.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X)
open Sharp.Frame (basis SlabField Smooth)
open Planar (Base strip)
open Tensor (covariantEquiv components)

variable {r : ℕ} {K s : ℝ} {z : Base}

def form (U : Tensor X 0 r) : X [×r]→L[ℝ] ℝ where
  toMultilinearMap := covariantEquiv X r U
  cont := by
    change Continuous (fun v => covariantEquiv X r U v)
    rw [funext (Observer.expand (covariantEquiv X r U) basis)]
    refine continuous_finsetSum _ fun w _ => continuous_const.mul (continuous_finsetProd _ ?_)
    exact fun i _ => (basis.coord (w i)).continuous_of_finiteDimensional.comp (continuous_apply i)

theorem form_basis (U : Tensor X 0 r) (I : Fin 0 → Fin 2) (w : Fin r → Fin 2) :
    form U (basis ∘ w) = components basis 0 r U (I,w) := by
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  rfl

theorem form_smul (t : ℝ) (U : Tensor X 0 r) (v : Fin r → X) :
    form (t • U) v = t * form U v := by
  change covariantEquiv X r (t • U) v = _
  rw [map_smul]
  rfl

private theorem slot (U : Tensor X 0 r) (w : Fin r → Fin 2) (i : Fin r) (v : X) :
    form U (Function.update (basis ∘ w) i v) =
      ∑ j, basis.dualBasis j v * components basis 0 r U (Fin.elim0,Function.update w i j) := by
  rw [← ContinuousMultilinearMap.toContinuousLinearMap_apply]
  conv_lhs => rw [← basis.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← form_basis U Fin.elim0,Function.comp_update]

theorem dt_basis (I : Set ℝ) (A : Base → X →L[ℝ] X) (F : SlabField 0 r)
    (z : Base) (w : Fin r → Fin 2) :
    form (SectionCurl.Dt I A F z) (basis ∘ w) =
      derivWithin (fun t => form (F (t,z.2)) (basis ∘ w)) I z.1 -
      ∑ i, form (F z) (Function.update (basis ∘ w) i (A z (basis (w i)))) := by
  simp only [form_basis _ Fin.elim0,slot,SectionCurl.Dt,LinearEquiv.apply_symm_apply,
    Tensor.covar_apply,Matrix.of_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,
    add_zero,Tensor.frameMatrix_apply,Sharp.Frame.Spatial.array]

private def readForm (r : ℕ) :
    (Tensor.Index (Fin 2) 0 r → ℝ) →L[ℝ] (X [×r]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => form ((components basis 0 r).symm a)
    map_add' := by
      intro a b
      rw [map_add]
      apply ContinuousMultilinearMap.ext
      intro v
      change covariantEquiv X r (_ + _) v = _
      rw [map_add]
      rfl
    map_smul' := by
      intro c a
      rw [map_smul]
      exact ContinuousMultilinearMap.ext fun v => form_smul _ _ v }

private theorem readForm_components (U : Tensor X 0 r) :
    readForm r (components basis 0 r U) = form U := by
  change form ((components basis 0 r).symm _) = _
  rw [LinearEquiv.symm_apply_apply]

theorem time_form {F : SlabField 0 r} (hf : Smooth s F) (hz : z ∈ strip s)
    (A : Base → X →L[ℝ] X) :
    HasDerivWithinAt (fun t => form (F (t,z.2)))
      (form (SectionCurl.Dt (Icc 0 s) A F z) + Chart.slotAction (E := X) r (A z) (form (F z)))
      (Icc 0 s) z.1 := by
  let a := fun t => components basis 0 r (F (t,z.2))
  let b := fun w => derivWithin (fun t => a t w) (Icc 0 s) z.1
  have ha : HasDerivWithinAt a b (Icc 0 s) z.1 :=
    hasDerivWithinAt_pi.mpr fun w => Planar.Geometry.time_derivative (hf w.1 w.2) hz.1 z.2
  have hd := (readForm r).hasFDerivAt.comp_hasDerivWithinAt z.1 ha
  simp only [Function.comp_def,a,readForm_components] at hd
  refine hd.congr_deriv ?_
  have h (w : Fin r → Fin 2) :
      readForm r b (basis ∘ w) =
        (form (SectionCurl.Dt (Icc 0 s) A F z) + Chart.slotAction (E := X) r (A z) (form (F z)))
          (basis ∘ w) := by
    change form ((components basis 0 r).symm b) _ = _
    rw [form_basis _ Fin.elim0,LinearEquiv.apply_symm_apply,add_apply,
      dt_basis,Chart.slotAction_apply]
    simp only [Function.comp_apply,sub_add_cancel,form_basis _ Fin.elim0,b,a]
  exact ContinuousMultilinearMap.ext fun v => DFunLike.congr_fun
    (Basis.ext_multilinear (fun _ : Fin r => basis)
      (f := (readForm r b).toMultilinearMap)
      (g := (form (SectionCurl.Dt (Icc 0 s) A F z) +
        Chart.slotAction (E := X) r (A z) (form (F z))).toMultilinearMap) h) v


theorem moving_rule (hs : 0 < s) (n : ℝ) (A : Base → X →L[ℝ] X) {F : SlabField 0 r} (hf : Smooth s F)
    (hz : z ∈ strip s) {Y : Fin r → Base → X} (hy : ∀ i, ContDiffOn ℝ ∞ (Y i) (strip s)) :
    form (n⁻¹ • SectionCurl.Dt (Icc 0 s) A F z) (fun i => Y i z) =
      n⁻¹ * derivWithin (fun t => form (F (t,z.2)) (fun i => Y i (t,z.2))) (Icc 0 s) z.1 -
        ∑ i, form (F z) (Function.update (fun j => Y j z) i (n⁻¹ •
          (derivWithin (fun t => Y i (t,z.2)) (Icc 0 s) z.1 + A z (Y i z)))) := by
  have hd := (time_form hf hz A).hasFDerivWithinAt.continuousMultilinearMap_apply
    (g := fun i t => Y i (t,z.2))
    (fun i => (Planar.Geometry.time_derivative (hy i) hz.1 z.2).hasFDerivWithinAt)
  have he := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs _ hz.1)
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,one_smul,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousMultilinearMap.apply_apply,Chart.slotAction_apply] at he
  rw [form_smul,he]
  simp only [ContinuousMultilinearMap.map_update_smul,smul_eq_mul,
    ContinuousMultilinearMap.map_update_add,← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem moving (H : PlaneEnergy K s) {F : SlabField 0 r} (hf : Smooth s F)
    (hz : z ∈ strip s) {Y : Fin r → Base → X} (hy : ∀ i, ContDiffOn ℝ ∞ (Y i) (strip s)) :
    form (H.DL F z) (fun i => Y i z) =
      H.L (fun y => form (F y) (fun i => Y i y)) z -
        ∑ i, form (F z) (Function.update (fun j => Y j z) i (H.vector (Y i) z)) :=
  moving_rule H.time.1 (H.n z) H.A hf hz hy

end Curvature.Optical.PlaneEnergy

namespace Curvature.Optical.Transported

open Sharp (X)
open Sharp.Frame (SlabField Smooth)
open ClosedData
open PlaneEnergy (form)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {d : ClosedData 0 s E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X} {ρ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X

/-- Screen projection in parameter coordinates. -/
def retract (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) : (ℝ × E) →ₗ[ℝ] X :=
  (P.screenEquiv hρ hz hx).symm.toLinearMap.comp (d.screenIn_valid hρ (P.mem hz) hx).project

theorem retract_Z (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) (v : X) :
    P.retract hρ hz hx (P.ZIn ρ z v) = v := by
  change (P.screenEquiv hρ hz hx).symm
    ((d.screenIn_valid hρ (P.mem hz) hx).project (P.screenEquiv hρ hz hx v)) = _
  rw [Screen.Valid.project_subtype,LinearEquiv.symm_apply_apply]

def ambientL (ρ : OpenPartialHomeomorph M E) (Y : ℝ × X → X) (z : ℝ × X) :=
  (P.n z)⁻¹ • Along.cov D (P.ΦIn ρ) (d.Γ ρ) (1,0) (fun y => P.ZIn ρ y (Y y)) z

theorem retract_ambientL (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) {Y : ℝ × X → X} (hy : ContDiffOn ℝ ∞ Y D) :
    P.retract hρ hz hx (P.ambientL ρ Y z) = (P.n z)⁻¹ •
      (derivWithin (fun t => Y (t,z.2)) (Icc 0 s) z.1 + P.A z (Y z)) := by
  have hd := ((P.smooth_ZIn hρ hz hx).regular hz.1).differentiableWithinAt (by simp)
  have hu := unique d.lt z hz.1
  have hv := hy.differentiableOn (by simp) z hz.1
  have he : Along.cov D (P.ΦIn ρ) (d.Γ ρ) (1,0) (fun y => P.ZIn ρ y (Y y)) z =
      P.ZIn ρ z (fderivWithin ℝ Y D z (1,0)) + P.derivativeZ ρ z (Y z) := by
    rw [derivativeZ,Along.cov,Along.cov,fderivWithin_clm_apply hu hd hv,
      fderivWithin_clm_apply hu hd (differentiableWithinAt_const _)]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      fderivWithin_const_apply,zero_apply,map_zero,zero_add]
    abel
  have hA : (d.screenIn_valid hρ (P.mem hz) hx).project (P.derivativeZ ρ z (Y z)) =
      P.screenEquiv hρ hz hx (P.A z (Y z)) :=
    Subtype.ext (P.projected_derivativeZ hρ hz hx (Y z))
  rw [ambientL,he,map_smul,map_add,P.retract_Z hρ hz hx,
    (time_derivative hv).derivWithin (uniqueDiffOn_Icc d.lt _ hz.1.1)]
  simp only [retract,LinearMap.comp_apply,hA,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

/-- Restrict the ambient derivative of the tensor extended by
projection in each slot to the moving screen vectors. -/
theorem projected_slots (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : z ∈ P.domain)
    (hx : x z ∈ ρ.source) {r : ℕ} {F : SlabField 0 r} (hf : Smooth s F)
    {Y : Fin r → ℝ × X → X} (hy : ∀ i, ContDiffOn ℝ ∞ (Y i) D) :
    form ((P.n z)⁻¹ • P.Dt F z) (fun i => Y i z) =
      (P.n z)⁻¹ * derivWithin (fun t => form (F (t,z.2)) (fun i => Y i (t,z.2))) (Icc 0 s) z.1 -
      ∑ i, form (F z) (P.retract hρ hz hx ∘ Function.update
        (fun j => P.ZIn ρ z (Y j z)) i (P.ambientL ρ (Y i) z)) := by
  rw [Dt,PlaneEnergy.moving_rule d.lt _ P.A hf hz.1 hy]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_update,P.retract_ambientL hρ hz hx (hy i)]
  simp only [Function.comp_def,P.retract_Z hρ hz hx]

end Curvature.Optical.Transported
