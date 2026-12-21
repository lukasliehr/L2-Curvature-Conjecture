import Curvature.Graph.SmoothMap.Overlap.Normal
import Curvature.Graph.CoefficientFormula.Generic

/-!
# The scalar product with the graph acceleration

Work in product labels, then push the normal and the graph
acceleration through the same isometric ambient change. This
retains the individual second-form components before contraction.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.Intrinsic
open Jacobi (lift row multiplier)
open NormalFoliation (time space)
open SmoothMap.Overlap (Normalized)
open Sobolev (axis)

variable {F : Param → Chart.Form Param} {D : Set Param} {x : X} {z : Param}
    {L : Param → Param} {r : X → ℝ} {p : Slope}

theorem acceleration (hF : Chart.IsMetricOn F D) (hz : (r x,x) ∈ D)
    (hr : ContDiffAt ℝ ∞ r x) (hL : DifferentiableAt ℝ L (r x,x)) (u v : X)
    (he : ∀ᶠ y in 𝓝 x, F (r y,y) (L (r y,y)) (lift (fderiv ℝ r y) v) = 0) :
    let a := (r x,x)
    let e := lift (fderiv ℝ r x)
    (-F a (fderiv ℝ L a (e u) + Chart.christoffel F a (e u) (L a)) (e v)) =
      F a (L a) (fderiv ℝ (fderiv ℝ r) x u v • time X + Chart.christoffel F a (e u) (e v)) := by
  intro a e
  have hd := (hF.smooth.contDiffAt (hF.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hc : HasFDerivAt (fun y => (r y,y)) e x :=
    (hr.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id x)
  have hh : HasFDerivAt (fun y => lift (fderiv ℝ r y) v)
      (((fderiv ℝ (fderiv ℝ r) x).flip v).prod 0) x :=
    (Chart.hasFDerivAt_eval ((hr.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt
      (by simp)).hasFDerivAt v).prodMk (hasFDerivAt_const _ _)
  have hm := (((hd.hasFDerivAt.comp (f := fun y => (r y,y)) x hc).clm_apply
    (hL.hasFDerivAt.comp (f := fun y => (r y,y)) x hc)).clm_apply hh).fderiv
  have h := DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun y => F (r y,y) (L (r y,y)) (lift (fderiv ℝ r y) v)) =ᶠ[𝓝 x] fun _ => 0 from he)) u
  simp only [Function.comp_def] at hm
  rw [hm,fderiv_const_apply,zero_apply] at h
  have h₀ : (((fderiv ℝ (fderiv ℝ r) x).flip v).prod (0 : X →L[ℝ] X)) u =
      fderiv ℝ (fderiv ℝ r) x u v • time X := by
    change (fderiv ℝ (fderiv ℝ r) x u v,(0:X)) = _
    simp [time,Prod.smul_mk]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    hF.compatible hz,h₀] at h
  simp only [map_add,add_apply]
  unfold a e at *
  linarith

theorem normalized_local (F : Chart.Form Param) (p : Slope) (u : Param)
    (hn : ∀ v, F u (lift p v) = 0) :
    ∀ w, F u w = F u (time X) * row p w := by
  intro w
  have he : w = row p w • time X + lift p w.2 := by
    simp [Jacobi.row_apply,Jacobi.lift_apply,time,Prod.smul_mk,Prod.mk_add_mk]
  exact (congrArg (F u) he).trans (by rw [map_add,hn,map_smul,add_zero,smul_eq_mul,mul_comm])

theorem normal_push {G : MetricField} {Z : WaveMap} {O : Set Einstein.X}
    (P : Chart.MetricPullbackOn Z F G D D O) (hz : z ∈ D)
    (ht : G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hp : (induced G Z z p).PosDef) (u : Param)
    (hu : F z u u = -1) (hf : F z u (time X) < 0)
    (hn : ∀ v, F z u (lift p v) = 0) :
    fderiv ℝ Z z u = Graph.normal G Z z p := by
  have he := normalized_local (F z) p u hn
  have hh : Normalized (F z) p (F z u (time X)) := ⟨hf,u,hu,he⟩
  have hm := hh.unique (P.source.invertible _ hz) (SmoothMap.Overlap.normalized P hz ht hp)
  apply (P.target.invertible _ (P.mapsTo hz)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := P.surjective hz w
  rw [← P.metric _ hz,he,Jacobi.normal_push P hz hp,hm]

end Curvature.Graph.Intrinsic
