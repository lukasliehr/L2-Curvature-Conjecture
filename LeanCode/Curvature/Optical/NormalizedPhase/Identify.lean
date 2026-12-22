import Curvature.Optical.NormalizedPhase.Local

/-!
# The optical family of a normalized phase

The chart fields of `Phase.optics` are b, L, V and log b at the angle of the chart point.
The first order data agree on the whole patch, so the laws of `AngularGeometry.Jet` hold for the
coefficients of Definition `st:fd119-1:phase` at every point and angle. All derived fields
are smooth up to the faces, also jointly with the angle.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open NormalData (Event Family Model)
open AngularGeometry (Patch LocalMetric LocalOptics Jet dot)
open Dispersive (angularD velocity)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ}

/-- The angle of a point in the chart at θ. -/
abbrev angle (θ : Sphere) (y : ChartPlane) : Sphere := (extChartAt (𝓡 2) θ).symm y

@[simp] theorem angle_self (θ : Sphere) : angle θ (extChartAt (𝓡 2) θ θ) = θ :=
  (extChartAt (𝓡 2) θ).left_inv (mem_extChartAt_source θ)

namespace Phase

variable {P : Product τ m I} {U : Family} (h : Phase P U) (θ : Sphere)
include h

section Identify

variable {q : Event × ChartPlane} (hq : q ∈ (P.patch θ).R)
include hq

theorem optics_D (X : Event) :
    (h.optics θ).D (h.optics θ).u q X = -P.dU U q.1 (angle θ q.2) X := by
  have hp := ((P.mem_patch θ).mp hq).1
  change fderivWithin ℝ (fun z : Event => -U (z.1,z.2,_)) P.slab q.1 X = _
  rw [fderivWithin_fun_neg (P.unique _ hp)]
  rfl

theorem optics_b : (h.optics θ).b q = P.b U q.1 (angle θ q.2) := by
  have hp := ((P.mem_patch θ).mp hq).1
  change ((h.optics θ).D (h.optics θ).u q (P.T q.1))⁻¹ = _
  rw [h.optics_D θ hq,← h.TU_eq hp,h.TU_b hp,neg_neg,inv_inv]

theorem optics_L : (h.optics θ).L q = P.L U q.1 (angle θ q.2) := by
  have hp := ((P.mem_patch θ).mp hq).1
  refine (P.metric_invertible hp).injective (ContinuousLinearMap.ext fun X => ?_)
  have hl := LocalOptics.L_lower (P := h.optics θ) hq X
  rw [h.optics_D θ hq,h.optics_b θ hq] at hl
  rw [h.L_pair hp]
  exact hl.trans (by ring)

theorem optics_N : (h.optics θ).N q = (0,P.V U q.1 (angle θ q.2)) := by
  change (h.optics θ).L q - P.T q.1 = _
  rw [h.optics_L θ hq,Product.L,add_sub_cancel_left]

theorem optics_logb : (h.optics θ).logb q = Real.log (P.b U q.1 (angle θ q.2)) :=
  congrArg Real.log (h.optics_b θ hq)

theorem optics_jet : (h.optics θ).jet q = P.jet U q.1 (angle θ q.2) := by
  have hp := ((P.mem_patch θ).mp hq).1
  have hy := ((P.mem_patch θ).mp hq).2
  have hL : (h.optics θ).cov (h.optics θ).L q =
      P.cov (fun z => P.L U z (angle θ q.2)) q.1 :=
    (LocalMetric.cov_congr (P := P.localMetric θ) (Y := (h.optics θ).L)
      (Z := fun q => P.L U q.1 (angle θ q.2)) (fun w hw => h.optics_L θ hw) hq).trans rfl
  have hb : (h.optics θ).D (h.optics θ).logb q =
      fderivWithin ℝ (fun z => Real.log (P.b U z (angle θ q.2))) P.slab q.1 :=
    (Patch.D_congr (P := P.patch θ) (f := (h.optics θ).logb)
      (f' := fun q => Real.log (P.b U q.1 (angle θ q.2))) (fun w hw => h.optics_logb θ hw) hq)
  change Jet.mk (P.metric q.1) (P.T q.1) ((h.optics θ).N q) (P.cov P.T q.1)
    ((h.optics θ).cov (h.optics θ).L q) (fderivWithin ℝ (fun q => Real.log (P.n q)) P.slab q.1)
    ((h.optics θ).D (h.optics θ).logb q) = _
  rw [hL,hb,h.optics_N θ hq]
  rfl

end Identify

/-- The laws of an optical one-jet at every point of the product. -/
theorem laws {p : Event} (hp : p ∈ P.slab) : (P.jet U p θ).Laws := by
  have hq : (p,extChartAt (𝓡 2) θ θ) ∈ (P.patch θ).R :=
    (P.mem_patch θ).mpr ⟨hp,mem_extChartAt_target θ⟩
  have hl := LocalOptics.laws (P := h.optics θ) hq
  rwa [h.optics_jet θ hq,angle_self] at hl

/-! ### Smoothness jointly with the angle -/

theorem smooth_b : (P.patch θ).Smooth fun q => P.b U q.1 (angle θ q.2) :=
  (LocalOptics.smooth_b (P := h.optics θ)).congr fun _ hq => (h.optics_b θ hq).symm

theorem smooth_logb : (P.patch θ).Smooth fun q => Real.log (P.b U q.1 (angle θ q.2)) :=
  (LocalOptics.smooth_logb (P := h.optics θ)).congr fun _ hq => (h.optics_logb θ hq).symm

theorem smooth_L : (P.patch θ).Smooth fun q => P.L U q.1 (angle θ q.2) :=
  (LocalOptics.smooth_L (P := h.optics θ)).congr fun _ hq => (h.optics_L θ hq).symm

theorem smooth_V : (P.patch θ).Smooth fun q => P.V U q.1 (angle θ q.2) :=
  (Patch.Smooth.map contDiff_snd (LocalOptics.smooth_N (P := h.optics θ))).congr fun q hq => by
    simp only [h.optics_N θ hq]

omit h in
/-- A field at the angle θ itself. -/
theorem fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → Sphere → F}
    (hf : (P.patch θ).Smooth fun q => f q.1 (angle θ q.2)) :
    ContDiffOn ℝ ∞ (fun p => f p θ) P.slab := by
  have hc : ContDiff ℝ ∞ (fun p : Event => (p,extChartAt (𝓡 2) θ θ)) :=
    contDiff_id.prodMk contDiff_const
  have hh := ContDiffOn.comp (s := P.slab) hf hc.contDiffOn fun p hp =>
    (P.mem_patch θ).mpr ⟨hp,mem_extChartAt_target θ⟩
  exact hh.congr fun p _ => congrArg (f p) (angle_self θ).symm

end Phase

end Curvature.Optical.NormalizedPhase
