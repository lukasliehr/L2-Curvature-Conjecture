import Curvature.Initial.AngularIncrement.Arc

/-!
# Mixed angular and spatial partials

Lemma 62.5 (`st:fm084-1:angular-increment`). The radial extension
represents the angular differential in the Euclidean tangent plane.
It is smooth locally near every point of the sphere. The two
Cartesian directional derivatives commute on that neighbourhood.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space planeAt identifyPlane tangentIncl roundAngle sphereVelocity)
open Coercivity (radial radial_smooth radial_unit)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace AngularIncrement
open AngularChain (d)
open Sobolev (Gradient classicalGradient axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Space × Sphere → E} {M : ℝ}

def spatial (v : Space × Sphere → E) (z : Space × Sphere) : Gradient 3 E :=
  classicalGradient (fun y => v (y,z.2)) z.1

def extend (v : Space × Sphere → E) (z : Space × Space) :=
  v (z.1,radial z.2)

private theorem partial_x {f : Space × Space → E} {x y : Space}
    (hf : DifferentiableAt ℝ f (x,y)) (a : Space) :
    fderiv ℝ (fun z => f (z,y)) x a = fderiv ℝ f (x,y) (a,0) :=
  by exact DFunLike.congr_fun (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv a

private theorem partial_y {f : Space × Space → E} {x y : Space}
    (hf : DifferentiableAt ℝ f (x,y)) (a : Space) :
    fderiv ℝ (fun z => f (x,z)) y a = fderiv ℝ f (x,y) (0,a) :=
  by exact DFunLike.congr_fun (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv a

private theorem mixed_partial {f : Space × Space → E} {x y : Space}
    (hf : ContDiffAt ℝ ∞ f (x,y)) (a b : Space) :
    fderiv ℝ (fun z => fderiv ℝ (fun u => f (u,z)) x a) y b =
      fderiv ℝ (fun u => fderiv ℝ (fun z => f (u,z)) y b) x a := by
  let L : Space → Space × Space := fun z => (x,z)
  let R : Space → Space × Space := fun u => (u,y)
  have hl := hasFDerivAt_prodMk_right (𝕜 := ℝ) x y
  have hr := hasFDerivAt_prodMk_left (𝕜 := ℝ) x y
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hh : ∀ᶠ z in 𝓝 (x,y), DifferentiableAt ℝ f z :=
    ((hf.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).eventually (by simp)).mono
      fun _ ht => ht.differentiableAt one_ne_zero
  have h₁ : (fun z => fderiv ℝ (fun u => f (u,z)) x a) =ᶠ[𝓝 y]
      ((ContinuousLinearMap.apply ℝ E (a,(0:Space))) ∘ ((fderiv ℝ f) ∘ L)) :=
    (hl.continuousAt.eventually hh).mono fun _ hz => partial_x hz a
  have h₂ : (fun u => fderiv ℝ (fun z => f (u,z)) y b) =ᶠ[𝓝 x]
      ((ContinuousLinearMap.apply ℝ E ((0:Space),b)) ∘ ((fderiv ℝ f) ∘ R)) :=
    (hr.continuousAt.eventually hh).mono fun _ hu => partial_y hu b
  rw [h₁.fderiv_eq,h₂.fderiv_eq]
  have h₃ := DFunLike.congr_fun
    (((ContinuousLinearMap.apply ℝ E (a,(0:Space))).hasFDerivAt.comp y (hd.comp y hl)).fderiv) b
  have h₄ := DFunLike.congr_fun
    (((ContinuousLinearMap.apply ℝ E ((0:Space),b)).hasFDerivAt.comp x (hd.comp x hr)).fderiv) a
  refine h₃.trans (Eq.trans ?_ h₄.symm)
  exact (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp) (0,b) (a,0)

variable (hv : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,E) ∞ v)

include hv

theorem smooth_extend (x : Space) (w : Sphere) :
    ContDiffAt ℝ ∞ (extend v) (x,w.val) := by
  have hs : ContMDiffAt 𝓘(ℝ,Space × Space) (𝓡 2) ∞
      (radial ∘ Prod.snd) (x,w.val) :=
    (radial_smooth w).comp (x,w.val) contDiff_snd.contMDiff.contMDiffAt
  exact ((hv (x,radial w.val)).comp (x,w.val)
    (contDiff_fst.contMDiff.contMDiffAt.prodMk hs)).contDiffAt

theorem smooth_extend_spatial (x : Space) (w : Sphere) :
    ContDiffAt ℝ ∞ (extend (spatial v)) (x,w.val) := by
  have hs := smooth_extend hv x w
  have hh : ∀ᶠ z in 𝓝 (x,w.val), DifferentiableAt ℝ (extend v) z :=
    ((hs.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).eventually (by simp)).mono
      fun _ ht => ht.differentiableAt one_ne_zero
  refine (contDiffAt_piLp 2).mpr fun i => ?_
  refine ((hs.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := (axis i,(0:Space))))).congr_of_eventuallyEq ?_
  exact hh.mono fun z hz => partial_x hz (axis i)

theorem spatial_smooth :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Gradient 3 E) ∞ (spatial v) := by
  let L : Space × Sphere → Space × Space := fun z => (z.1,z.2.val)
  have hl : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space × Space) ∞ L :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd)
  have he : spatial v = extend (spatial v) ∘ L := by
    funext z
    simp only [Function.comp_apply,extend,L,radial_unit]
  rw [he]
  exact fun z => (smooth_extend_spatial hv z.1 z.2).contMDiffAt.comp z (hl z)

theorem gradient_angular (w : Sphere) (e : planeAt w) (x : Space) :
    angular (spatial v) w e x = classicalGradient (angular v w e) x := by
  have hD : DifferentiableAt ℝ (fun z => extend (spatial v) (x,z)) w.val :=
    ((smooth_extend_spatial hv x w).differentiableAt (by simp)).comp w.val
      (hasFDerivAt_prodMk_right x w.val).differentiableAt
  apply PiLp.ext
  intro i
  have h := DFunLike.congr_fun
    (((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => E) i).hasFDerivAt.comp w.val
      hD.hasFDerivAt).fderiv) e.val
  exact h.symm.trans (mixed_partial (smooth_extend hv x w) (axis i) e.val)

end AngularIncrement
end Curvature.Initial
