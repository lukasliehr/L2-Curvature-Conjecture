import Curvature.Optical.CutTrace.Transfer.Tangent

/-!
# Curvature slots on a transported cut

For `st:a16-null-curvature:trace`, evaluate the four signed slots in
the orientation of the given normal product. The Gaussian curvature
is the intrinsic curvature in the transported basis.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutTrace.Transfer

open Sharp (X)
open ClosedData
open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s)

local notation "R" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,E)
local notation "C" => H.d.cutLevel ht

attribute [local instance] charts manifold CutLevel.finite

theorem gauss (x : X) :
    (C).K (point H ht x) (frame H ht x) = CutTrace.gauss H (t,x) := by
  let e := diffeo H ht
  let ξ := IsometricPullback.chart e.symm (chartAt X x)
  have ha : ξ ∈ maximalAtlas R ∞ (Leaf H ht) :=
    IsometricPullback.chart_atlas e.symm (chart_mem_maximalAtlas (I := R) (n := ∞) x)
  have hh : ξ (point H ht x) = x := e.symm_apply_apply x
  have hx : point H ht x ∈ ξ.source := mem_univ _
  have hξ : (ξ.symm : X → Leaf H ht) = e := rfl
  have hg : coefficients ξ ((C).γ H.u₀) = fun y => H.γ (t,y) := by
    unfold coefficients
    rw [hξ]
    exact induced H ht
  have he (v : X) : differential ha hx (push H ht x v) = v := by
    have hm : (differential ha hx).symm v = push H ht x v := by
      rw [differential_symm_apply,hξ,hh]
      rfl
    rw [← hm,ContinuousLinearEquiv.apply_symm_apply]
  rw [CutLevel.K,((C).riemannian H.u₀).toSmoothMetric.four_inChart ha hx,hg,hh,
    frame_apply,frame_apply,he,he]
  rfl

theorem signed_rho (x : X) : ((H.cut ht).signed (point H ht x)).rho = H.ρ (t,x) := by
  have hz : (t,x) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  let p := H.Φ (t,x)
  letI := tangent_finite S p.2
  have hx := mem_chart_source E p.2
  have ha := chart_mem_maximalAtlas (I := S) (n := ∞) p.2
  change 1/4 * Bel.value (H.d.cutCurvature p) (H.d.B p) (H.d.L p) (H.d.B p) (H.d.L p) = _
  rw [H.d.cutCurvature_in_chart ha (H.mem hz).1 hx,H.d.linear_L ha (H.mem hz) hx,
    H.d.linear_B ha (H.mem hz) hx]
  rfl

theorem signed_sigma (x : X) :
    ((H.cut ht).signed (point H ht x)).sigma = CutTrace.sigma H (t,x) := by
  rw [CutTrace.sigma,dif_pos (show (t,x) ∈ ClosedData.cylinder 0 s X from ClosedData.mem ht)]
  rfl

private theorem beta_value (x : X) (i : Pair) :
    ((H.cut ht).signed (point H ht x)).beta (frame H ht x i) =
      (1/2) * Bel.value (H.curvature (t,x)) (H.columns (t,x) (H.e t x i)) (H.outgoing (t,x))
        (H.incoming (t,x)) (H.outgoing (t,x)) := by
  have hz : (t,x) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  let p := H.Φ (t,x)
  letI := tangent_finite S p.2
  have hx := mem_chart_source E (H.x (t,x))
  have ha := chart_mem_maximalAtlas (I := S) (n := ∞) (H.x (t,x))
  rw [frame_apply]
  change 1/2 * Bel.value (H.d.cutCurvature p)
    ((H.d.cutLift ht (point H ht x)).e (push H ht x (H.e t x i))).val
    (H.d.L p) (H.d.B p) (H.d.L p) = _
  have hp := H.mem hz
  have he : linear ha hx
      ((H.d.cutLift ht (point H ht x)).e (push H ht x (H.e t x i))).val =
      H.columns (t,x) (H.e t x i) :=
    (congrArg (linear ha hx) (lift_push H ht x (H.e t x i))).trans
      (H.lift_coordinates ha hz hx _)
  have hl : linear ha hx (H.d.L p) = H.outgoing (t,x) := H.d.linear_L ha hp hx
  have hb : linear ha hx (H.d.B p) = H.incoming (t,x) := H.d.linear_B ha hp hx
  refine congrArg ((1/2:ℝ) * ·) ((H.d.cutCurvature_in_chart ha hp.1 hx _ _ _ _).trans ?_)
  exact congrArg₂ (fun w l => Bel.value (H.curvature (t,x)) w l
    (linear ha hx (H.d.B p)) l) he hl |>.trans
    (congrArg (fun r => Bel.value (H.curvature (t,x)) (H.columns (t,x) (H.e t x i))
      (H.outgoing (t,x)) r (H.outgoing (t,x))) hb)

theorem signed_beta (x : X) (i : Pair) :
    ((H.cut ht).signed (point H ht x)).beta (frame H ht x i) = first H H.β i (t,x) :=
  (beta_value H ht x i).trans (H.β_apply (t,x) (H.e t x i)).symm

theorem signed_betaBar (x : X) (i : Pair) :
    ((H.cut ht).signed (point H ht x)).betaBar (frame H ht x i) = betaBar H i (t,x) := by
  have hz : (t,x) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  let p := H.Φ (t,x)
  letI := tangent_finite S p.2
  have hx := mem_chart_source E (H.x (t,x))
  have ha := chart_mem_maximalAtlas (I := S) (n := ∞) (H.x (t,x))
  rw [frame_apply]
  change 1/2 * Bel.value (H.d.cutCurvature p)
    ((H.d.cutLift ht (point H ht x)).e (push H ht x (H.e t x i))).val
    (H.d.B p) (H.d.B p) (H.d.L p) = _
  erw [lift_push,H.d.cutCurvature_in_chart ha (H.mem hz).1 hx,H.d.linear_L ha (H.mem hz) hx,
    H.d.linear_B ha (H.mem hz) hx,H.lift_coordinates ha hz hx]
  rfl

end Curvature.Optical.CutTrace.Transfer
