import Curvature.Optical.MassiveShear.FaceConnection

/-!
# Charts of a cut and the derivative of components

For `st:a19-massive-shear:differentiation`. A chart of the cut `P_{t,v,ω}` carries the metric of the
cut to the plane. In an orthonormal frame of the chart, the derivative of the components of a screen
tensor is the component of the screen derivative plus the connection of the plane metric.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Curvature.Chart (Form Lin)
open Function (update)
open PhaseSlab (metric_slice)
open Sharp (X)
open Sharp.Frame (Word)
open Slab (side)
open Transported (Along.At Along.cov Along.tangent)

/-- A smooth chart into the cut at the time `t` and the angle `θ`, with the induced metric and an
orthonormal frame on the plane. -/
structure Sheet {S : ℝ} (G : Geometry S) (t : ℝ) (θ : Sphere) where
  time : t ∈ Icc 0 S
  κ : X → Space
  L : Massive.Plane
  smooth : ContDiff ℝ ∞ κ
  level : ∀ y w, G.phase.dslice (t,κ y) θ (fderiv ℝ κ y w) = 0
  metric : ∀ y u w, L.g y u w = G.slab.metric (t,κ y) (0,fderiv ℝ κ y u) (0,fderiv ℝ κ y w)

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

local notation "ρ₀" => chartAt Space (0 : Space)

/-- The point of the slab with the coordinate `y`. -/
def Φ (y : X) : ℝ × Space := (t,C.κ y)

/-- The differential of the chart as a map into the slab. -/
def lift (y : X) : X →L[ℝ] ℝ × Space := (ContinuousLinearMap.inr ℝ ℝ Space).comp (fderiv ℝ C.κ y)

/-- The frame as spacetime vectors. -/
def E (y : X) (i : Fin 2) : ℝ × Space := C.lift y (C.L.e y i)

theorem lift_apply (w : X) : C.lift y w = (0,fderiv ℝ C.κ y w) := rfl

theorem Φ_smooth : ContDiff ℝ ∞ C.Φ := contDiff_const.prodMk C.smooth

theorem lift_smooth : ContDiff ℝ ∞ C.lift :=
  contDiff_const.clm_comp (C.smooth.fderiv_right (m := ∞) (by simp))

theorem E_smooth (i : Fin 2) : ContDiff ℝ ∞ fun y => C.E y i :=
  C.lift_smooth.clm_apply (C.L.regular i)

theorem tangent (w : X) : fderiv ℝ C.Φ y w = C.lift y w := by
  have h := ((hasFDerivAt_const t y).prodMk
    ((C.smooth.differentiable (by simp)) y).hasFDerivAt)
  have h' : HasFDerivAt C.Φ _ y := h
  rw [h'.fderiv]
  rfl

theorem mem : C.Φ y ∈ ClosedData.cylinder 0 S Space := ClosedData.mem (p := C.Φ y) C.time

theorem along : Along.At (univ : Set X) (ClosedData.cylinder 0 S Space) C.Φ G.slab.metric
    G.conn y := by
  have hm : (G.closed θ).metricIn ρ₀ = G.slab.metric := G.slab.metricIn_space 0
  have hc : (G.closed θ).Γ ρ₀ = G.conn := rfl
  have hρ : ρ₀ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas 0
  have hp := C.mem y
  have hx : (C.Φ y).2 ∈ (ρ₀ : OpenPartialHomeomorph Space Space).source := mem_univ _
  have h₁ : ContDiffWithinAt ℝ ∞ ((G.closed θ).metricIn ρ₀) (ClosedData.cylinder 0 S Space)
      (C.Φ y) := ((G.closed θ).metricIn_ext (p := C.Φ y) hρ hp hx).regular hp
  have h₂ : ((G.closed θ).metricIn ρ₀ (C.Φ y)).IsInvertible :=
    (G.closed θ).metricIn_invertible (p := C.Φ y) hρ hp hx
  have h₃ (q : ℝ × Space) (hq : q ∈ ClosedData.cylinder 0 S Space) (u v : ℝ × Space) :
      (G.closed θ).metricIn ρ₀ q u v = (G.closed θ).metricIn ρ₀ q v u :=
    (G.closed θ).metricIn_symm (p := q) hρ hq (mem_univ _) u v
  have h : Along.At (univ : Set X) (ClosedData.cylinder 0 S Space) C.Φ ((G.closed θ).metricIn ρ₀)
      ((G.closed θ).Γ ρ₀) y :=
    { src := uniqueDiffOn_univ
      tgt := ClosedData.unique G.pos
      mem := mem_univ _
      acc := by simp
      maps := fun z _ => C.mem z
      chart := C.Φ_smooth.contDiffWithinAt
      metric := h₁.differentiableWithinAt (by simp)
      symmetric := by filter_upwards [self_mem_nhdsWithin] with q hq using h₃ q hq
      inverse := h₂
      connection := (G.closed θ).Γ_apply ρ₀ _ }
  rwa [hm,hc] at h

theorem metric_lift (u w : X) : G.slab.metric (C.Φ y) (C.lift y u) (C.lift y w) = C.L.g y u w :=
  (C.metric y u w).symm

/-- The frame is an orthonormal pair of the screen. -/
theorem screenPair : G.phase.ScreenPair (C.Φ y) θ (C.E y) where
  mem _ := (PositivePhase.plane_iff (p := C.Φ y) C.time (mem_univ θ)).mpr ⟨rfl,C.level y _⟩
  pair i j := (C.metric_lift y _ _).trans (C.L.ortho y i j)

theorem cov_lift {Y : X → X} (hY : DifferentiableAt ℝ Y y) (w : X) :
    Along.cov univ C.Φ G.conn w (fun z => C.lift z (Y z)) y =
      Along.cov univ C.Φ G.conn w (fun z => C.lift z (Y y)) y + C.lift y (fderiv ℝ Y y w) := by
  have hl := ((C.lift_smooth.differentiable (by simp)) y).hasFDerivAt
  have h₁ := (hl.clm_apply hY.hasFDerivAt).fderiv
  have h₂ := (hl.clm_apply (hasFDerivAt_const (Y y) y)).fderiv
  rw [Along.cov,Along.cov,fderivWithin_univ,fderivWithin_univ,h₁,h₂]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add]
  abel

/-- The connection along the chart of a constant field is the one of the plane metric. -/
theorem cov_const (v u w : X) :
    G.slab.metric (C.Φ y) (Along.cov univ C.Φ G.conn v (fun z => C.lift z u) y) (C.lift y w) =
      C.L.g y (Curvature.Chart.christoffel C.L.g y v u) w := by
  have hA := C.along y
  have hP : Curvature.Chart.IsMetricOn C.L.g univ :=
    ⟨isOpen_univ,C.L.smooth.contDiffOn,fun x _ => C.L.metric.symm x,fun x _ =>
      Curvature.Chart.Form.invertible_of_injective (C.L.metric.nondegenerate x)⟩
  let b (v u w : X) := G.slab.metric (C.Φ y)
    (Along.cov univ C.Φ G.conn v (fun z => C.lift z u) y) (C.lift y w)
  have hl (u : X) : (fun z => C.lift z u) = Along.tangent univ C.Φ u := by
    funext z
    rw [Along.tangent,fderivWithin_univ,C.tangent]
  have ht (v u w : X) : b v u w = b u v w := by
    change G.slab.metric _ (Along.cov _ _ _ _ (fun z => C.lift z u) y) _ =
      G.slab.metric _ (Along.cov _ _ _ _ (fun z => C.lift z v) y) _
    rw [hl u,hl v,hA.torsion v u]
  have hd (u : X) : DifferentiableWithinAt ℝ (fun z => C.lift z u) univ y :=
    ((C.lift_smooth.clm_apply contDiff_const).differentiable
      (by simp) y).differentiableWithinAt
  have hp (v u w : X) : fderiv ℝ C.L.g y v u w = b v u w + b v w u := by
    have h := hA.pairing v (hd u) (hd w)
    have he : (fun z => G.slab.metric (C.Φ z) (C.lift z u) (C.lift z w)) =
        fun z => C.L.g z u w := funext fun z => C.metric_lift z u w
    rw [he,fderivWithin_univ] at h
    have h₁ := (((C.L.smooth.differentiable (by simp)) y).hasFDerivAt.clm_apply
      (hasFDerivAt_const u y)).clm_apply (hasFDerivAt_const w y)
    rw [h₁.fderiv] at h
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      zero_apply,map_zero,zero_add] at h
    exact h.trans (congrArg (_ + ·) (hA.symm _ _))
  have hk := hP.christoffel_lower (mem_univ y) v u w
  change b v u w = _
  rw [hk,hp,hp,hp]
  linarith [ht v u w,ht v w u,ht u w v]

/-- The connection of the frame is the one of the plane. -/
theorem conn_frame (w : X) (i k : Fin 2) :
    G.slab.metric (C.Φ y) (Along.cov univ C.Φ G.conn w (fun z => C.E z i) y) (C.E y k) =
      C.L.omega y w k i := by
  change G.slab.metric (C.Φ y) (Along.cov univ C.Φ G.conn w (fun z => C.lift z (C.L.e z i)) y)
    (C.lift y (C.L.e y k)) = _
  rw [C.cov_lift y ((C.L.regular i).differentiable (by simp) y),map_add,add_apply,C.cov_const,
    C.metric_lift,← add_apply,← map_add,add_comm]
  rfl

section Components

variable {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}

/-- The component of a tensor in the frame. -/
def entry (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (w : Word r) (y : X) : ℝ :=
  T (C.Φ y) fun i => C.E y (w i)

variable (hT : G.phase.ScreenTensor θ T)
include hT

/-- The components of a smooth screen tensor are smooth. -/
theorem entry_smooth (w : Word r) : ContDiff ℝ ∞ (C.entry T w) := by
  have h₁ : ContDiff ℝ ∞ fun y => T (C.Φ y) := contDiffOn_univ.mp
    ((Face.tensor_smooth hT).comp C.Φ_smooth.contDiffOn fun y _ => ⟨C.time,mem_univ _⟩)
  let M := (ContinuousLinearMap.id ℝ ((ℝ × Space) [×r]→L[ℝ] ℝ)).continuousMultilinearMapOption
  have h : ContDiff ℝ ∞ (fun w : ((ℝ × Space) [×r]→L[ℝ] ℝ) × (Fin r → ℝ × Space) => M fun _ => w) :=
    M.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact h.comp (h₁.prodMk (contDiff_pi.mpr fun i => C.E_smooth (w i)))

/-- A screen tensor sees the components of its arguments in the frame. -/
theorem slot_frame (w : Word r) (i : Fin r) (Y : ℝ × Space) :
    T (C.Φ y) (update (fun i => C.E y (w i)) i Y) =
      ∑ k, G.slab.metric (C.Φ y) Y (C.E y k) * C.entry T (update w i k) y := by
  have hs := C.screenPair y
  have he : (fun j => G.phase.proj (C.Φ y) θ (update (fun i => C.E y (w i)) i Y j)) =
      update (fun i => C.E y (w i)) i (G.phase.proj (C.Φ y) θ Y) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]
      exact hs.fix C.time (mem_univ θ) (w j)
  rw [← hT.screen (C.Φ y) C.time,pull_apply,he,hs.proj C.time (mem_univ θ)]
  refine ((T (C.Φ y)).toMultilinearMap.map_update_sum Finset.univ i _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  change T (C.Φ y) (update _ i (_ • C.E y k)) = _
  rw [ContinuousMultilinearMap.map_update_smul,smul_eq_mul,entry]
  refine congrArg (_ * ·) (congrArg (T (C.Φ y)) (funext fun j => ?_))
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
  · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]

/-- The derivative of the components in the frame of the chart. -/
theorem entry_deriv (v : X) (w : Word r) : fderiv ℝ (C.entry T w) y v =
    G.phase.DP θ T (C.Φ y) (C.lift y v) (fun i => C.E y (w i)) +
      ∑ i, ∑ k, C.L.omega y v k (w i) * C.entry T (update w i k) y := by
  have hs := C.screenPair y
  have h₁ : HasFDerivAt (fun y => T (C.Φ y)) ((fderivWithin ℝ T (side (Icc 0 S) Space)
      (C.Φ y)).comp (fderiv ℝ C.Φ y)) y :=
    (((Face.tensor_smooth hT (C.Φ y) ⟨C.time,mem_univ _⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp_hasFDerivAt y
        ((C.Φ_smooth.differentiable (by simp)) y).hasFDerivAt
          (.of_forall fun _ => ⟨C.time,mem_univ _⟩))
  have h₂ (i : Fin r) := (((C.E_smooth (w i)).differentiable (by simp)) y).hasFDerivAt
  have h := (h₁.continuousMultilinearMap_apply h₂).fderiv
  have hd : G.phase.DP θ T (C.Φ y) (C.lift y v) (fun i => C.E y (w i)) =
      G.slab.covT (C.Φ y) T (C.lift y v) (fun i => C.E y (w i)) := by
    rw [PositivePhase.DP,pull_apply,G.slab.covT_congr (p := C.Φ y) hT.screen C.time]
    exact congrArg _ (funext fun i => hs.fix C.time (mem_univ θ) (w i))
  have hc (i : Fin r) : ∑ k, C.L.omega y v k (w i) * C.entry T (update w i k) y =
      T (C.Φ y) (update (fun i => C.E y (w i)) i
        (Along.cov univ C.Φ G.conn v (fun z => C.E z (w i)) y)) := by
    rw [C.slot_frame y hT w i]
    exact Finset.sum_congr rfl fun k _ => by rw [C.conn_frame]
  change fderiv ℝ (fun y => T (C.Φ y) fun i => C.E y (w i)) y v = _
  rw [h,hd,covT_space]
  simp only [hc,Along.cov,ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  simp only [add_apply,ContinuousLinearMap.comp_apply,_root_.sum_apply,
    ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply,
    Along.tangent,fderivWithin_univ,C.tangent]
  change _ = _ - ∑ i, T (C.Φ y) (update (fun i => C.E y (w i)) i (G.conn (C.Φ y)
    (C.lift y v) (C.E y (w i)))) + (_ + _)
  have hf (a b c : ℝ) : a + b = a - c + (b + c) := by ring
  exact hf _ _ _

end Components

end Sheet

end Curvature.Optical.MassiveShear
