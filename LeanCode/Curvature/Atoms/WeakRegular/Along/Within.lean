import Curvature.Geometry.Connection

/-!
# Changing the ambient Christoffel symbols up to a face

For `st:strategyoftheproof:weakly-regular`, the overlap between
two ambient charts need only be relatively open in the model.
Differentiate the metric identity within the overlap. Its second
derivative is symmetric at each point in the closure of the interior.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace.Within

open Chart

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set F} {x : F}

private theorem eval {A : F → F →L[ℝ] V} {D : F →L[ℝ] F →L[ℝ] V}
    (h : HasFDerivWithinAt A D s x) (v : F) :
    HasFDerivWithinAt (fun y => A y v) (D.flip v) s x := by
  simpa using h.clm_apply (hasFDerivWithinAt_const v x s)

variable {G H : F → Form F} {U W : Set F} {f : F → F}
    (hG : IsMetricOn G U) (hH : IsMetricOn H W)
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hx : x ∈ s) (hu : x ∈ U) (hw : f x ∈ W)
    (he : ∀ᶠ y in 𝓝[s] x, ∀ v w, G y v w =
      H (f y) (fderivWithin ℝ f s y v) (fderivWithin ℝ f s y w))

include hG hH hs hf hx hu hw he

private theorem metric_derivative (u v w : F) :
    let D := fderivWithin ℝ f s
    let B := fderivWithin ℝ D s x
    fderiv ℝ G x u v w =
      H (f x) (D x v) (B u w) + (H (f x) (B u v) (D x w) +
        fderiv ℝ H (f x) (D x u) (D x v) (D x w)) := by
  intro D B
  have hdg := ((hG.smooth.contDiffAt (hG.isOpen.mem_nhds hu)).differentiableAt
    (by simp)).hasFDerivAt
  have hdh := ((hH.smooth.contDiffAt (hH.isOpen.mem_nhds hw)).differentiableAt
    (by simp)).hasFDerivAt
  have hdf := (hf.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hddf := ((hf.fderivWithin hs (m := ∞) (by simp)).differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  have hl := hasFDerivAt_eval (hasFDerivAt_eval hdg v) w
  have hr := ((hdh.comp_hasFDerivWithinAt x hdf).clm_apply (eval hddf v)).clm_apply (eval hddf w)
  have he' : (fun y => G y v w) =ᶠ[𝓝[s] x] fun y => H (f y) (D y v) (D y w) :=
    he.mono fun _ hy => hy v w
  have hh := hr.congr_of_eventuallyEq he' (he'.eq_of_nhdsWithin hx)
  exact DFunLike.congr_fun ((hl.hasFDerivWithinAt.fderivWithin (hs x hx)).symm.trans
    (hh.fderivWithin (hs x hx))) u

theorem christoffel_map (hcl : x ∈ closure (interior s))
    (hi : Function.Surjective (fderivWithin ℝ f s x)) (u v : F) :
    let D := fderivWithin ℝ f s
    D x (christoffel G x u v) =
      fderivWithin ℝ D s x u v + christoffel H (f x) (D x u) (D x v) := by
  intro D
  have hsym := (hf _ hx).isSymmSndFDerivWithinAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) hs hcl hx
  have hd := metric_derivative hG hH hs hf hx hu hw he
  have hm := he.self_of_nhdsWithin hx
  apply (hH.invertible _ hw).injective
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := hi z
  unfold D
  rw [← hm,hG.christoffel_lower hu,map_add,add_apply,hH.christoffel_lower hw,
    hd,hd,hd,hsym v u,hsym w u,hsym w v,
    hH.symm _ hw (fderivWithin ℝ f s x v)
      (fderivWithin ℝ (fderivWithin ℝ f s) s x u w)]
  ring

end Curvature.Atoms.NullFace.Within
