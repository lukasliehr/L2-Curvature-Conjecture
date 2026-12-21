import Curvature.Graph.SpatialFlow.Basic

/-!
# Differentiating the spatial flow

On the open strip, differentiation in time commutes with the spatial
derivative of either the flow or its differential. Differentiate
P R = D²Y and cancel the homogeneous term to recover the evolution
of the normalized second derivative. See `st:fd030-3:coefficients`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Param → E}
    {s : Set ℝ} {t : ℝ} {x : X}

theorem mixed (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ F (s ×ˢ univ)) (ht : t ∈ s)
    (x : X) (v : Param) :
    fderiv ℝ (fderiv ℝ F) (t,x) (1,0) v =
      fderiv ℝ (fun z : Param => deriv (fun u => F (u,z.2)) z.1) (t,x) v := by
  let W := s ×ˢ (univ : Set X)
  have hw : IsOpen W := ho.prod isOpen_univ
  have hh : (t,x) ∈ W := ⟨ht,trivial⟩
  have hc := hf.contDiffAt (hw.mem_nhds hh)
  have hd := (hc.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  have he : (fun z : Param => deriv (fun u => F (u,z.2)) z.1) =ᶠ[𝓝 (t,x)]
      (fun z => fderiv ℝ F z (1,0)) := by
    filter_upwards [hw.eventually_mem hh] with z hz
    exact dt_eq ((hf.contDiffAt (hw.mem_nhds hz)).differentiableAt (by simp))
  rw [he.fderiv_eq (𝕜 := ℝ),(Chart.hasFDerivAt_eval hd.hasFDerivAt ((1,0):Param)).fderiv]
  exact hc.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _

theorem dx_mixed (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ F (s ×ˢ univ)) (ht : t ∈ s)
    (x : X) (u : Param) (v : X) :
    fderiv ℝ (dx F) (t,x) u v = fderiv ℝ (fderiv ℝ F) (t,x) u (0,v) := by
  let W := s ×ˢ (univ : Set X)
  have hw : IsOpen W := ho.prod isOpen_univ
  have hh : (t,x) ∈ W := ⟨ht,trivial⟩
  have hd := ((dx_smooth hw hf).contDiffAt (hw.mem_nhds hh)).differentiableAt (by simp)
  have hd' := ((hf.fderiv_of_isOpen hw (m := ∞) (by simp)).contDiffAt
    (hw.mem_nhds hh)).differentiableAt (by simp)
  have he : (fun z => dx F z v) =ᶠ[𝓝 (t,x)] (fun z => fderiv ℝ F z (0,v)) := by
    filter_upwards [hw.eventually_mem hh] with z hz
    exact dx_eq ((hf.contDiffAt (hw.mem_nhds hz)).differentiableAt (by simp)) v
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [(Chart.hasFDerivAt_eval hd.hasFDerivAt v).fderiv,
    (Chart.hasFDerivAt_eval hd'.hasFDerivAt ((0,v):Param)).fderiv] at h
  exact DFunLike.congr_fun h u

theorem dx_time (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ F (s ×ˢ univ)) (ht : t ∈ s)
    (x : X) :
    deriv (fun u => dx F (u,x)) t =
      fderiv ℝ (fun y => deriv (fun u => F (u,y)) t) x := by
  have hw := ho.prod (isOpen_univ (X := X))
  have hh : (t,x) ∈ s ×ˢ univ := ⟨ht,trivial⟩
  have hd := ((dx_smooth hw hf).contDiffAt (hw.mem_nhds hh)).differentiableAt (by simp)
  let H := fun z : Param => deriv (fun u => F (u,z.2)) z.1
  have hm : DifferentiableAt ℝ H (t,x) := by
    have h₁ := ((hf.fderiv_of_isOpen hw (m := ∞) (by simp)).contDiffAt
      (hw.mem_nhds hh)).differentiableAt (by simp)
    refine (h₁.clm_apply (differentiableAt_const ((1,0) : Param))).congr_of_eventuallyEq ?_
    filter_upwards [hw.eventually_mem hh] with z hz
    exact dt_eq ((hf.contDiffAt (hw.mem_nhds hz)).differentiableAt (by simp))
  ext1 v
  rw [dt_eq hd,dx_mixed ho hf ht,mixed ho hf ht]
  exact (dx_eq hm v).symm

end General

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

theorem P_time (ht : t ∈ J) (x : X) :
    deriv (fun s => FirstJets.P O α i (s,x)) t =
      (fderiv ℝ (Ustar O α i t) (Strip.spatial O α i (t,x))).comp
        (FirstJets.P O α i (t,x)) := by
  change deriv (fun s => dx (Strip.spatial O α i) (s,x)) t = _
  rw [dx_time isOpen_Ioo (spatial_smooth O α i) ht]
  have he : (fun y => deriv (fun s => Strip.spatial O α i (s,y)) t) =
      Ustar O α i t ∘ (fun y => Strip.spatial O α i (t,y)) :=
    funext fun y => (FirstJets.time_hasDerivAt O α i ht y).deriv
  rw [he,fderiv_comp x ((Ustar_smooth O α i ht).differentiable (by simp) _)
    ((spatial_slice (spatial_smooth O α i) ht).differentiable (by simp) _)]
  rfl

theorem second_time (ht : t ∈ J) (x v w : X) :
    deriv (fun s => second O α i (s,x)) t v w =
      fderiv ℝ (Ustar O α i t) (Strip.spatial O α i (t,x)) (second O α i (t,x) v w) +
      fderiv ℝ (fderiv ℝ (Ustar O α i t)) (Strip.spatial O α i (t,x))
        (FirstJets.P O α i (t,x) v) (FirstJets.P O α i (t,x) w) := by
  let F := fun y => Strip.spatial O α i (t,y)
  let P₀ := fun y => FirstJets.P O α i (t,y)
  let A := fderiv ℝ (Ustar O α i t)
  have hf := (spatial_slice (spatial_smooth O α i) ht).differentiable (by simp) x
  have hp := (spatial_slice (FirstJets.P_smooth O α i) ht).differentiable (by simp) x
  have ha := ((Ustar_smooth O α i ht).fderiv_right
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiable (by simp) (F x)
  have he : (fun y => deriv (fun s => FirstJets.P O α i (s,y)) t) =
      fun y => A (F y) |>.comp (P₀ y) :=
    funext (P_time O α i ht)
  rw [second,dx_time isOpen_Ioo (FirstJets.P_smooth O α i) ht,he]
  have hh := DFunLike.congr_fun (fderiv_clm_comp (ha.comp x hf) hp) v
  rw [fderiv_comp _ ha hf] at hh
  exact DFunLike.congr_fun hh w

theorem R_time (ht : t ∈ J) (x v w : X) :
    deriv (fun s => R O α i (s,x)) t v w = (FirstJets.P O α i (t,x)).inverse
      (fderiv ℝ (fderiv ℝ (Ustar O α i t)) (Strip.spatial O α i (t,x))
        (FirstJets.P O α i (t,x) v) (FirstJets.P O α i (t,x) w)) := by
  have hp := ((P_smooth_time O α i x).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
    (by simp)
  have hr := ((R_smooth_time O α i x).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
    (by simp)
  have hd := ((time_slice (second_smooth O α i) x).contDiffAt
    (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hd' := ((hd.hasDerivAt.clm_apply (hasDerivAt_const t v)).clm_apply
    (hasDerivAt_const t w))
  have hr' := ((hr.hasDerivAt.clm_apply (hasDerivAt_const t v)).clm_apply
    (hasDerivAt_const t w))
  have hl := hp.hasDerivAt.clm_apply hr'
  have he : (fun s => FirstJets.P O α i (s,x) (R O α i (s,x) v w)) =ᶠ[𝓝 t]
      (fun s => second O α i (s,x) v w) :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hs => PR O α i hs x v w
  have hh := (hl.congr_of_eventuallyEq he.symm).unique hd'
  simp only [map_zero,add_zero,P_time O α i ht,ContinuousLinearMap.comp_apply,PR O α i ht,
    second_time O α i ht] at hh
  have hv := add_left_cancel hh
  have hi := FirstJets.P_invertible_open O α i ht x
  exact (hi.inverse_apply_self _).symm.trans (congrArg (FirstJets.P O α i (t,x)).inverse hv)

end Curvature.Graph.SpatialFlow
