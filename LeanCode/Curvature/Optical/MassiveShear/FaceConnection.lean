import Curvature.Optical.MassiveShear.FixedTime
import Curvature.Optical.MassiveShear.Setting
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# Differentiation of components along a face

For `st:fd116-2:incoming` and the later labels of the massive shear. The derivative of the
components of a screen tensor in the parallel frame is the component of the screen derivative plus
the connection of the frame. Along the sections this connection is the one of the plane at that
time. In time it vanishes, since the frame is parallel along `nL`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space ChartPlane)
open Curvature.Chart (Form Lin slotAction slotAction_apply)
open ClosedData (coords)
open Function (update)
open Heat.Parameter (Time)
open Massive (atTime)
open Sharp (X)
open Sharp.Frame (ListSpace Word Basis₂)
open Slab (side)
open Transported (Along.At Along.cov Along.tangent)

section Space

variable {J : Time.Domain} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : NormalSlab J E E) {p : ℝ × E} {r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem repT_space (x : E) (T : ℝ × E → (ℝ × E) [×r]→L[ℝ] ℝ) : repT (chartAt E x) T = T := by
  funext z
  change AngularGeometry.pull (frame (chartAt E x) (z.1,z.2)).inverse (T (z.1,z.2)) = T z
  rw [frame_space,ContinuousLinearMap.inverse_id]
  rfl

/-- The covariant derivative of a tensor in the coordinates of the model space. -/
theorem covT_space (T : ℝ × E → (ℝ × E) [×r]→L[ℝ] ℝ) (V : ℝ × E) (m : Fin r → ℝ × E) :
    D.covT p T V m = fderivWithin ℝ T (side J.carrier E) p V m -
      ∑ i, T p (update m i (D.ΓIn (chartAt E p.2) p V (m i))) := by
  have h : D.covT p T = fderivWithin ℝ T (side J.carrier E) p -
      ((slotAction (E := ℝ × E) r).flip (T p)).comp (D.ΓIn (chartAt E p.2) p) := by
    change D.covTIn (chartAt E p.2) (repT (chartAt E p.2) T) p = _
    rw [covTIn,repT_space]
  rw [h]
  change fderivWithin ℝ T (side J.carrier E) p V m -
    slotAction (E := ℝ × E) r (D.ΓIn (chartAt E p.2) p V) (T p) m = _
  rw [slotAction_apply]

end Space

/-- The connection of the slab in the coordinates of `ℝ³`. -/
def Geometry.conn {S : ℝ} (G : Geometry S) : ℝ × Space → Lin (ℝ × Space) (Lin (ℝ × Space)
    (ℝ × Space)) := G.slab.ΓIn (chartAt Space (0 : Space))

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {z : ℝ × X}
    (hz : z ∈ ClosedData.cylinder 0 S X)

local notation "ρ₀" => chartAt Space (0 : Space)

/-- The differential of the chart of the face, as a map into the slab. -/
def lift (z : ℝ × X) : X →L[ℝ] ℝ × Space := F.P.ZIn ρ₀ z

include hz

theorem along : Along.At (ClosedData.cylinder 0 S X) (ClosedData.cylinder 0 S Space) F.Φ
    G.slab.metric G.conn z := by
  have h := F.P.along (ρ := ρ₀) (chart_mem_maximalAtlas 0) ⟨hz,mem_univ _⟩ (mem_univ _)
  have hm : (G.closed θ).metricIn ρ₀ = G.slab.metric := G.slab.metricIn_space 0
  have hc : (G.closed θ).Γ ρ₀ = G.conn := rfl
  rw [hm,hc] at h
  exact h

theorem lift_apply (w : X) : F.lift z w = (0,F.setting.Z z w) := by
  have h := F.P.ZIn_apply (ρ := ρ₀) (chart_mem_maximalAtlas 0) ⟨hz,mem_univ _⟩ (mem_univ _) w
  refine h.trans (Prod.ext rfl ?_)
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (id : Space → Space) (F.x z) : Space →L[ℝ] Space)
    (F.P.Z z w) = F.P.Z z w
  rw [mfderiv_id]
  rfl

theorem E_lift (i : Fin 2) : F.E z i = F.lift z (F.e z.1 z.2 i) := (F.lift_apply hz _).symm

/-- The time derivative of the chart is `nL`. -/
theorem tangent_time : fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z (1,0) =
    G.slab.n (F.Φ z) • G.phase.L (F.Φ z) θ := by
  have h := F.P.time_ΦIn (ρ := ρ₀) (chart_mem_maximalAtlas 0) ⟨hz,mem_univ _⟩ (mem_univ _)
  have hV := (G.closed θ).VIn_eq (p := F.Φ z) (chart_mem_maximalAtlas (0 : Space))
    (F.setting.mem hz) (mem_univ _)
  have hi : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (id : Space → Space) (F.x z) : Space →L[ℝ] Space) =
      ContinuousLinearMap.id ℝ Space := mfderiv_id
  have hV' : (G.closed θ).VIn ρ₀ (F.Φ z) = (G.phase.N (F.Φ z) θ).2 := by
    refine hV.trans ?_
    change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (id : Space → Space) (F.x z) : Space →L[ℝ] Space)
      ((G.closed θ).V (F.Φ z)).2 = _
    rw [hi,Geometry.closed,PositivePhase.closed_V]
    rfl
  refine h.trans (congrArg (G.slab.n (F.Φ z) • ·) ?_)
  refine Prod.ext ?_ ?_
  · change (G.slab.n (F.Φ z))⁻¹ = (G.slab.T (F.Φ z)).1 + 0
    rw [add_zero]
    rfl
  · refine hV'.trans ?_
    change _ = 0 + (G.phase.N (F.Φ z) θ).2
    rw [zero_add]

/-- The derivatives along the parameters are the columns of the chart. -/
theorem tangent_space (w : X) : fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z (0,w) =
    (0,F.setting.Z z w) := F.lift_apply hz w

theorem lift_diff : DifferentiableWithinAt ℝ F.lift (ClosedData.cylinder 0 S X) z := by
  obtain ⟨g,W,hW,hzW,hg,he⟩ := F.P.smooth_ZIn (ρ := ρ₀) (chart_mem_maximalAtlas 0)
    ⟨hz,mem_univ _⟩ (mem_univ _)
  have h : DifferentiableWithinAt ℝ g (ClosedData.cylinder 0 S X ∩ W) z :=
    ((hg.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)).differentiableWithinAt
  exact (h.congr (fun y hy => (he hy).symm) (he ⟨hz,hzW⟩).symm).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hW.mem_nhds hzW))

theorem metric_lift (u w : X) : G.slab.metric (F.Φ z) (F.lift z u) (F.lift z w) =
    F.P.γ z u w := by
  have h := F.P.metric_pair (ρ := ρ₀) (chart_mem_maximalAtlas 0) ⟨hz,mem_univ _⟩ (mem_univ _) u w
  rw [show (G.closed θ).metricIn ρ₀ = G.slab.metric from G.slab.metricIn_space 0] at h
  exact h

/-- The derivative of a tangent field of the sections along the face. -/
theorem cov_lift {Y : ℝ × X → X} (hY : DifferentiableWithinAt ℝ Y (ClosedData.cylinder 0 S X) z)
    (V : ℝ × X) :
    Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn V (fun y => F.lift y (Y y)) z =
      Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn V (fun y => F.lift y (Y z)) z +
        F.lift z (fderivWithin ℝ Y (ClosedData.cylinder 0 S X) z V) := by
  have hu := (F.along hz).src z hz
  have h₁ := ((F.lift_diff hz).hasFDerivWithinAt.clm_apply hY.hasFDerivWithinAt).fderivWithin hu
  have h₂ := ((F.lift_diff hz).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const (Y z) z _)).fderivWithin hu
  rw [Along.cov,Along.cov,h₁,h₂]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add]
  abel

omit hz in
/-- The connection of the parallel frame along the face. -/
def frameConn (z V : ℝ × X) (i k : Fin 2) : ℝ :=
  G.slab.metric (F.Φ z) (Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn V
    (fun y => F.E y i) z) (F.E z k)

omit hz in
theorem frame_diff (hz : z ∈ ClosedData.cylinder 0 S X) (i : Fin 2) :
    DifferentiableWithinAt ℝ (fun y : ℝ × X => F.e y.1 y.2 i) (ClosedData.cylinder 0 S X) z :=
  (F.parallel.smooth i z hz).differentiableWithinAt (by simp)

theorem cov_frame (V : ℝ × X) (i : Fin 2) :
    Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn V (fun y => F.E y i) z =
      Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn V
        (fun y => F.lift y (F.e z.1 z.2 i)) z +
        F.lift z (fderivWithin ℝ (fun y : ℝ × X => F.e y.1 y.2 i)
          (ClosedData.cylinder 0 S X) z V) := by
  rw [← F.cov_lift hz (F.frame_diff hz i) V,Along.cov,Along.cov,
    fderivWithin_congr (fun y hy => F.E_lift hy i) (F.E_lift hz i),F.E_lift hz i]

/-- The frame is parallel in time. -/
theorem frameConn_time (i k : Fin 2) : F.frameConn z (1,0) i k = 0 := by
  have hK := F.P.derivativeZ_K (ρ := ρ₀) (chart_mem_maximalAtlas 0) ⟨hz,mem_univ _⟩ (mem_univ _)
    (F.e z.1 z.2 i) (F.e z.1 z.2 k)
  rw [show (G.closed θ).metricIn ρ₀ = G.slab.metric from G.slab.metricIn_space 0] at hK
  have hA := F.P.A_apply (z := z) ⟨hz,mem_univ _⟩ (F.e z.1 z.2 i) (F.e z.1 z.2 k)
  have hl : HasFDerivWithinAt (fun r : ℝ => ((r,z.2) : ℝ × X)) (ContinuousLinearMap.inl ℝ ℝ X)
      (Icc 0 S) z.1 := (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
  have hd := ((F.frame_diff hz i).hasFDerivWithinAt.comp_hasDerivWithinAt z.1
    hl.hasDerivWithinAt fun r hr => ClosedData.mem (p := (r,z.2)) hr).derivWithin
      (uniqueDiffOn_Icc G.pos z.1 hz.1)
  have hp := (F.parallel.derivative z.1 hz.1 z.2 i).derivWithin (uniqueDiffOn_Icc G.pos z.1 hz.1)
  have he : fderivWithin ℝ (fun y : ℝ × X => F.e y.1 y.2 i) (ClosedData.cylinder 0 S X) z (1,0) =
      -(F.P.A z (F.e z.1 z.2 i)) := hd.symm.trans hp
  rw [frameConn,F.cov_frame hz,map_add,add_apply,he,F.E_lift hz k,F.metric_lift hz]
  refine (congrArg (· + _) hK).trans ?_
  rw [map_neg,neg_apply,hA,add_neg_cancel]

omit hz F in
/-- The derivative along a section in its own coordinates. -/
theorem fderiv_section {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ × X → H}
    {t : ℝ} {y : X} (ht : t ∈ Icc 0 S)
    (hf : DifferentiableWithinAt ℝ f (ClosedData.cylinder 0 S X) (t,y)) (w : X) :
    HasFDerivAt (fun x => f (t,x)) ((fderivWithin ℝ f (ClosedData.cylinder 0 S X) (t,y)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)) y ∧
      fderivWithin ℝ f (ClosedData.cylinder 0 S X) (t,y) (0,w) =
        fderiv ℝ (fun x => f (t,x)) y w := by
  have h := hf.hasFDerivWithinAt.comp_hasFDerivAt (x := y) (hasFDerivAt_prodMk_right t y)
    (Eventually.of_forall fun x => ClosedData.mem (p := (t,x)) ht)
  refine ⟨h,?_⟩
  have h' : fderiv ℝ (fun x => f (t,x)) y = _ := h.fderiv
  rw [h']
  rfl

omit hz in
/-- The connection of a constant tangent field along a section is the one of its metric. -/
theorem cov_section (t : Time S) (y v' u w : X) :
    G.slab.metric (F.Φ (t,y)) (Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn (0,v')
      (fun y => F.lift y u) (t,y)) (F.lift (t,y) w) =
        F.P.γ (t,y) (Curvature.Chart.christoffel (atTime F.setting t).g y v' u) w := by
  have hz : ((t : ℝ),y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
  have hA := F.along hz
  let P := atTime F.setting t
  have hP : Curvature.Chart.IsMetricOn P.g univ :=
    ⟨isOpen_univ,P.smooth.contDiffOn,fun x _ => P.metric.symm x,fun x _ =>
      Curvature.Chart.Form.invertible_of_injective (P.metric.nondegenerate x)⟩
  let b (v u w : X) := G.slab.metric (F.Φ (t,y)) (Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn
    (0,v) (fun y => F.lift y u) (t,y)) (F.lift (t,y) w)
  have ht (v u w : X) : b v u w = b u v w :=
    congrArg (fun Y => G.slab.metric (F.Φ (t,y)) Y (F.lift (t,y) w)) (hA.torsion (0,v) (0,u))
  have hl (u : X) : DifferentiableWithinAt ℝ (fun y => F.lift y u) (ClosedData.cylinder 0 S X)
      (t,y) := (F.lift_diff hz).clm_apply (differentiableWithinAt_const u)
  have hγ : DifferentiableWithinAt ℝ F.P.γ (ClosedData.cylinder 0 S X) (t,y) :=
    (F.setting.toGeometry.γ_smooth (t,y) hz).differentiableWithinAt (by simp)
  have hp (v u w : X) : fderiv ℝ P.g y v u w = b v u w + b v w u := by
    have h := hA.pairing (0,v) (hl u) (hl w)
    have he : EqOn (fun y => G.slab.metric (F.Φ y) (F.lift y u) (F.lift y w))
        (fun y => F.P.γ y u w) (ClosedData.cylinder 0 S X) := fun y hy => F.metric_lift hy u w
    rw [fderivWithin_congr he (he hz)] at h
    have h₁ := fderiv_section t.property hγ v
    have h₂ : fderivWithin ℝ (fun y => F.P.γ y u w) (ClosedData.cylinder 0 S X) (t,y) (0,v) =
        fderivWithin ℝ F.P.γ (ClosedData.cylinder 0 S X) (t,y) (0,v) u w := by
      have h := ((hγ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const u _ _)).clm_apply
        (hasFDerivWithinAt_const w _ _)).fderivWithin (hA.src _ hz)
      rw [h]
      simp
    rw [h₂,h₁.2] at h
    refine h.trans (congrArg (_ + ·) ?_)
    exact hA.symm _ _
  have hk := hP.christoffel_lower (mem_univ y) v' u w
  change b v' u w = P.g y (Curvature.Chart.christoffel P.g y v' u) w
  rw [hk,hp,hp,hp]
  linarith [ht v' u w,ht v' w u,ht u w v']

omit hz in
/-- Along a section the connection of the frame is the one of the plane at that time. -/
theorem frameConn_space (t : Time S) (y w : X) (i k : Fin 2) :
    F.frameConn (t,y) (0,w) i k = (atTime F.setting t).omega y w k i := by
  have hz : ((t : ℝ),y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
  rw [frameConn,F.cov_frame hz,map_add,add_apply,F.E_lift hz k,F.cov_section,F.metric_lift hz,
    (fderiv_section t.property (F.frame_diff hz i) w).2,← add_apply,← map_add,add_comm]
  rfl

section Components

variable {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : G.phase.ScreenTensor θ T)
include hT

omit hz F in
theorem tensor_smooth : ContDiffOn ℝ ∞ T (side (Icc 0 S) Space) := by
  have h := hT.smooth ρ₀ (chart_mem_maximalAtlas 0)
  rw [repT_space] at h
  exact h.mono fun p hp => ⟨hp,mem_univ _,mem_univ _⟩

omit hT in
theorem E_smooth (i : Fin 2) :
    ContDiffWithinAt ℝ ∞ (fun y => F.E y i) (ClosedData.cylinder 0 S X) z := by
  obtain ⟨g,W,hW,hzW,hg,he⟩ := F.P.smooth_ZIn (ρ := ρ₀) (chart_mem_maximalAtlas 0)
    ⟨hz,mem_univ _⟩ (mem_univ _)
  have h : ContDiffWithinAt ℝ ∞ F.lift (ClosedData.cylinder 0 S X) z :=
    ((hg.contDiffAt (hW.mem_nhds hzW)).contDiffWithinAt.congr (s := ClosedData.cylinder 0 S X ∩ W)
      (fun y hy => (he hy).symm) (he ⟨hz,hzW⟩).symm).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (hW.mem_nhds hzW))
  exact (h.clm_apply (F.parallel.smooth i z hz)).congr (fun y hy => F.E_lift hy i) (F.E_lift hz i)

/-- The components of a smooth screen tensor along the face are smooth up to the caps. -/
theorem comp_smooth (w : Word r) : ContDiffWithinAt ℝ ∞ (fun y => F.comp T y w)
    (ClosedData.cylinder 0 S X) z := by
  have h₁ : ContDiffWithinAt ℝ ∞ (fun y => T (F.Φ y)) (ClosedData.cylinder 0 S X) z :=
    (tensor_smooth hT (F.Φ z) ⟨hz.1,mem_univ _⟩).comp z (F.along hz).chart
      fun y hy => ⟨hy.1,mem_univ _⟩
  let C := (ContinuousLinearMap.id ℝ ((ℝ × Space) [×r]→L[ℝ] ℝ)).continuousMultilinearMapOption
  have h : ContDiff ℝ ∞ (fun w : ((ℝ × Space) [×r]→L[ℝ] ℝ) × (Fin r → ℝ × Space) => C fun _ => w) :=
    C.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact h.contDiffAt.comp_contDiffWithinAt z
    (h₁.prodMk (contDiffWithinAt_pi.mpr fun i => F.E_smooth hz (w i)))

/-- A screen tensor sees the components of its arguments in the frame. -/
theorem slot_frame (w : Word r) (i : Fin r) (Y : ℝ × Space) :
    T (F.Φ z) (update (fun i => F.E z (w i)) i Y) =
      ∑ k, G.slab.metric (F.Φ z) Y (F.E z k) * F.comp T z (update w i k) := by
  have hs := F.screenPair hz
  have hp : (F.Φ z).1 ∈ Icc 0 S := hz.1
  have he : (fun j => G.phase.proj (F.Φ z) θ (update (fun i => F.E z (w i)) i Y j)) =
      update (fun i => F.E z (w i)) i (G.phase.proj (F.Φ z) θ Y) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]
      exact hs.fix hp (mem_univ θ) (w j)
  rw [← hT.screen (F.Φ z) hp,pull_apply,he,hs.proj hp (mem_univ θ)]
  refine ((T (F.Φ z)).toMultilinearMap.map_update_sum Finset.univ i _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  change T (F.Φ z) (update _ i (_ • F.E z k)) = _
  rw [ContinuousMultilinearMap.map_update_smul,smul_eq_mul,F.comp_apply]
  refine congrArg (_ * ·) (congrArg (T (F.Φ z)) (funext fun j => ?_))
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
  · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]

/-- The derivative of the components in the parallel frame. -/
theorem comp_deriv (V : ℝ × X) (w : Word r) :
    fderivWithin ℝ (fun y => F.comp T y w) (ClosedData.cylinder 0 S X) z V =
      G.phase.DP θ T (F.Φ z) (fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z V)
        (fun i => F.E z (w i)) +
        ∑ i, ∑ k, F.frameConn z V (w i) k * F.comp T z (update w i k) := by
  have hA := F.along hz
  have hs := F.screenPair hz
  have hp : (F.Φ z).1 ∈ Icc 0 S := hz.1
  have h₁ : HasFDerivWithinAt (fun y => T (F.Φ y)) ((fderivWithin ℝ T (side (Icc 0 S) Space)
      (F.Φ z)).comp (fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z))
        (ClosedData.cylinder 0 S X) z :=
    ((tensor_smooth hT (F.Φ z) ⟨hz.1,mem_univ _⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp z hA.df.hasFDerivWithinAt fun y hy => ⟨hy.1,mem_univ _⟩
  have h₂ (i : Fin r) := ((F.E_smooth hz (w i)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have h := (h₁.continuousMultilinearMap_apply h₂).fderivWithin (hA.src z hz)
  have hd : G.phase.DP θ T (F.Φ z) (fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z V)
      (fun i => F.E z (w i)) = G.slab.covT (F.Φ z) T
        (fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z V) (fun i => F.E z (w i)) := by
    rw [PositivePhase.DP,pull_apply,G.slab.covT_congr hT.screen hp]
    exact congrArg _ (funext fun i => hs.fix hp (mem_univ θ) (w i))
  have hc (i : Fin r) : ∑ k, F.frameConn z V (w i) k * F.comp T z (update w i k) =
      T (F.Φ z) (update (fun i => F.E z (w i)) i (Along.cov (ClosedData.cylinder 0 S X) F.Φ G.conn V
        (fun y => F.E y (w i)) z)) := (F.slot_frame hz hT w i _).symm
  change fderivWithin ℝ (fun y => T (F.Φ y) fun i => F.E y (w i)) _ z V = _
  rw [h,hd,covT_space]
  simp only [hc,Along.cov,ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  simp only [add_apply,ContinuousLinearMap.comp_apply,_root_.sum_apply,
    ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  change _ = _ - ∑ i, T (F.Φ z) (update (fun i => F.E z (w i)) i (G.conn (F.Φ z)
    (fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) z V) (F.E z (w i)))) + (_ + _)
  have hf (a b c : ℝ) : a + b = a - c + (b + c) := by ring
  exact hf _ _ _

end Components

end Face

end Curvature.Optical.MassiveShear
