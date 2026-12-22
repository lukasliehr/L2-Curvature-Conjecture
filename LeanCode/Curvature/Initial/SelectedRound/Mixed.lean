import Curvature.Initial.SelectedRound.Hessian

/-!
# Differentiating the first angular jet at fixed direction

The radial extension gives a continuous linear map on the
tangent plane. On a spatial neighbourhood its values and the
derivatives of the great-circle curves agree. Differentiating
this equality gives the mixed derivative without extending
the unit direction to a vector field.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedRound
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open ForcedStrip (Direction)
open SelectedAngular (Seed ArcBounds Pointwise jet mixed hessian)
open Coercivity (radial radial_smooth radial_unit symbol symbol_apply)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {V : Seed} {x : Ambient} {w : Sphere} {M : ℝ}
    (hs : ContMDiffAt ((𝓘(ℝ,Ambient)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ V (x,w))
    (h : ArcBounds V w x M)

def extension (V : Seed) (p : Ambient × Ambient) := V (p.1,radial p.2)

private theorem partial_angular {f : Ambient × Ambient → ℝ} {a b : Ambient}
    (hf : DifferentiableAt ℝ f (a,b)) (v : Ambient) :
    fderiv ℝ (fun z => f (a,z)) b v = fderiv ℝ f (a,b) (0,v) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp b
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a b)).fderiv v

theorem angular_apply (hd : DifferentiableAt ℝ (extension V) (x,w.val)) (v : planeAt w) :
    Optical.angular V w x v = fderiv ℝ (extension V) (x,w.val) (0,v.val) := by
  obtain ⟨u,rfl⟩ := (identifyPlane w).surjective v
  have he : DifferentiableAt ℝ (fun z => extension V (x,z)) w.val :=
    hd.comp w.val (hasFDerivAt_prodMk_right x w.val).differentiableAt
  have hh := AngularChain.restrict he u
  rw [show (fun z => extension V (x,z)) ∘ (Subtype.val : Sphere → Ambient) =
      fun z => V (x,z) by funext z; simp only [Function.comp_apply,extension,radial_unit]] at hh
  rw [Optical.angular_apply,← hh,partial_angular hd,Angular.identifyPlane_coe]

theorem jet_apply (hd : DifferentiableAt ℝ (extension V) (x,w.val)) (d : Direction w) :
    jet V w d 1 x = Optical.angular V w x d.tangentVector := by
  have he : DifferentiableAt ℝ (fun z => extension V (x,z)) w.val :=
    hd.comp w.val (hasFDerivAt_prodMk_right x w.val).differentiableAt
  have hh : DifferentiableAt ℝ (fun z => extension V (x,z)) (d.arc 0).val := by
    rwa [d.arc_zero]
  have ht := (hh.hasFDerivAt.comp_hasDerivAt 0 d.arc_jet.first).deriv
  rw [d.arc_zero,partial_angular hd] at ht
  rw [jet,iteratedDeriv_one,angular_apply hd]
  refine Eq.trans ?_ ht
  exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => by
    simp only [Function.comp_apply,extension,radial_unit])

def restrictAngular (w : Sphere) :
    ((Ambient × Ambient) →L[ℝ] ℝ) →L[ℝ] (planeAt w →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (planeAt w) (Ambient × Ambient) ℝ).flip
    ((0 : planeAt w →L[ℝ] Ambient).prod (planeAt w).subtypeL)

include hs

theorem smooth_extension : ContDiffAt ℝ ∞ (extension V) (x,w.val) := by
  have he : ContMDiffAt 𝓘(ℝ,Ambient × Ambient) (𝓡 2) ∞
      (radial ∘ Prod.snd) (x,w.val) :=
    (radial_smooth w).comp (x,w.val) contDiff_snd.contMDiff.contMDiffAt
  have hz : ContMDiffAt ((𝓘(ℝ,Ambient)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ V (x,radial w.val) := by
    rwa [radial_unit]
  exact (hz.comp (x,w.val) (contDiff_fst.contMDiff.contMDiffAt.prodMk he)).contDiffAt

theorem nearby : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (extension V) (y,w.val) := by
  have hh := ((smooth_extension hs).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).eventually (by simp)
  have hc : ContinuousAt (fun y : Ambient => (y,w.val)) x :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact (hc.eventually hh).mono fun _ hy => hy.differentiableAt one_ne_zero

theorem angular_smooth : ContDiffAt ℝ ∞ (Optical.angular V w) x := by
  let L : Ambient → Ambient × Ambient := fun y => (y,w.val)
  have hl : ContDiffAt ℝ ∞ L x := contDiffAt_id.prodMk contDiffAt_const
  have hd := ((smooth_extension hs).fderiv_right (m := ∞) (by simp)).comp x hl
  refine ((restrictAngular w).contDiff.contDiffAt.comp x hd).congr_of_eventuallyEq ?_
  filter_upwards [nearby hs] with y hy
  exact ContinuousLinearMap.ext fun v => angular_apply hy v

theorem mixed_eq (v : Ambient) (d : Direction w) :
    mixed V w x v d.tangentVector = fderiv ℝ (jet V w d 1) x v := by
  let L := ContinuousLinearMap.apply ℝ ℝ d.tangentVector
  have hh : jet V w d 1 =ᶠ[𝓝 x] L ∘ Optical.angular V w :=
    (nearby hs).mono fun y hy => jet_apply hy d
  rw [hh.fderiv_eq,(L.hasFDerivAt.comp x
    ((angular_smooth hs).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

end Curvature.Initial.SelectedRound
