import Curvature.Einstein.State.Metric
import Curvature.Einstein.State.Slab
import Curvature.Einstein.Spacetime
import Curvature.Einstein.Signature

/-!
# Spacetime metric of a smooth state path

In `st:a15-wave:iteration`, the spatial and temporal coordinates of
the state give the complete first jet of a jointly smooth metric.
The construction is on the given open two-sided slab. The primitive
uses the actual initial field, with no spatial integrability assumption
on the undifferentiated metric.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis)
open Reduction (E State decode toJet)

def openSlab (T : ℝ) : Set Einstein.X := {p | p 0 ∈ Ioo (-T) T}

def inSpacetime {V : Type*} (F : Field V) (p : Einstein.X) : V :=
  F (p 0) (spacePart p)

def metricField (G : Field E) (p : Einstein.X) : Sym 4 :=
  decode (G (p 0) (spacePart p))

variable {T : ℝ} {K L : Region} {G : Field E} {U : Field State} {p : Einstein.X}

theorem isOpen_openSlab (T : ℝ) : IsOpen (openSlab T) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous

theorem point_mem_openSlab {t : ℝ} (ht : t ∈ Ioo (-T) T) (x : Domain) :
    point t x ∈ openSlab T := ht

@[simp] theorem inSpacetime_point {V : Type*} (F : Field V) (t : ℝ) (x : Domain) :
    inSpacetime F (point t x) = F t x := by simp [inSpacetime]

@[simp] theorem metricField_point (G : Field E) (t : ℝ) (x : Domain) :
    metricField G (point t x) = decode (G t x) := by simp [metricField]

theorem inSpacetime_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hT : 0 < T) {F : Field V} (h : BoundedJets (Icc (-T) T) ⊤ F) :
    ContDiffOn ℝ ∞ (inSpacetime F) (openSlab T) :=
  (h.joint hT).comp spacetime.symm.contDiff.contDiffOn
    (fun _ hp => ⟨Ioo_subset_Icc_self hp,mem_univ _⟩)

theorem inSpacetime_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Field V} (hf : DifferentiableAt ℝ (inSpacetime F) p) {v : V}
    (hp : p ∈ openSlab T)
    (ht : HasDerivWithinAt (fun s => F s (spacePart p)) v (Icc (-T) T) (p 0)) :
    fderiv ℝ (inSpacetime F) p (axis 0) = v := by
  have hd : HasDerivAt (fun s => point s (spacePart p)) (axis 0) (p 0) := by
    rw [← spacetime_time]
    exact spacetime.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have he := hf.hasFDerivAt.comp_hasDerivAt_of_eq _ hd (point_spacePart p).symm
  have he' : HasDerivAt (fun s => F s (spacePart p))
      (fderiv ℝ (inSpacetime F) p (axis 0)) (p 0) := by
    simpa only [Function.comp_def,inSpacetime_point] using he
  exact he'.unique (ht.hasDerivAt (Icc_mem_nhds hp.1 hp.2))

theorem inSpacetime_space {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Field V} (hf : DifferentiableAt ℝ (inSpacetime F) p) (j : Fin 3) :
    fderiv ℝ (inSpacetime F) p (axis j.succ) =
      fderiv ℝ (F (p 0)) (spacePart p) (axis j) := by
  let L : Domain →L[ℝ] Einstein.X := spacetime.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ Domain)
  have he : HasFDerivAt (fun x => point (p 0) x) L (spacePart p) :=
    spacetime.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (p 0) (spacePart p))
  have hd : HasFDerivAt (inSpacetime F) (fderiv ℝ (inSpacetime F) p)
      (point (p 0) (spacePart p)) := by rw [point_spacePart]; exact hf.hasFDerivAt
  have hv := DFunLike.congr_fun (hd.comp _ he).fderiv (axis j)
  have hL : L (axis j) = axis j.succ := spacetime_space j
  simpa only [Function.comp_def,inSpacetime_point,ContinuousLinearMap.comp_apply,hL] using hv.symm

namespace SmoothPath
variable (h : SmoothPath K L T G U)
include h

theorem state_smooth : ContDiffOn ℝ ∞ (inSpacetime U) (openSlab T) :=
  inSpacetime_smooth h.time h.smooth.boundedJets

theorem encoded_smooth : ContDiffOn ℝ ∞ (inSpacetime G) (openSlab T) :=
  inSpacetime_smooth h.time (h.boundedJets h.smooth)

theorem metric_smooth : ContDiffOn ℝ ∞ (metricField G) (openSlab T) :=
  decode.contDiff.comp_contDiffOn h.encoded_smooth

theorem metric_values : MapsTo (metricField G) (openSlab T) L.carrier :=
  fun _ hp => h.values _ (Ioo_subset_Icc_self hp) _

theorem metric_regular : MapsTo (metricField G) (openSlab T) regular :=
  h.metric_values.mono_right L.regular_subset

theorem metric_signature (hp : p ∈ openSlab T) :
    Symmetric.negativeIndex (metricField G p).val = 1 ∧
    Symmetric.positiveIndex (metricField G p).val = 3 ∧
    (metricField G p).val 0 0 < 0 ∧ (Einstein.spatial (metricField G p).val).PosDef :=
  L.signature (h.metric_values hp)

theorem metric_jet (hp : p ∈ openSlab T) :
    Einstein.jet (metricField G) p = toJet (U (p 0) (spacePart p)) := by
  have hd := (h.encoded_smooth.contDiffAt ((isOpen_openSlab T).mem_nhds hp)).differentiableAt (by simp)
  have ht : p 0 ∈ Icc (-T) T := Ioo_subset_Icc_self hp
  funext i
  rw [Einstein.jet,show metricField G = decode ∘ inSpacetime G from rfl,
    (decode.hasFDerivAt.comp p hd.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,Reduction.toJet_apply]
  apply congrArg decode
  cases i using Fin.cases with
  | zero => exact inSpacetime_time hd hp (h.time_derivative ht _)
  | succ j => exact (inSpacetime_space hd j).trans ((h.gradient _ ht _).2 j)

theorem metric_initial : Einstein.HasData (openSlab T) (metricField G)
    (fun x => decode (G 0 x)) (fun x => decode (Reduction.row 0 (U 0 x))) := by
  intro x hx
  rw [jetWithin_eq ((isOpen_openSlab T).interior_eq.symm ▸ hx),h.metric_jet hx]
  simp

end SmoothPath
end Curvature.Einstein.Iteration
