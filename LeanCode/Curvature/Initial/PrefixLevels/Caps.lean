import Curvature.Initial.Structure
import Curvature.Initial.Structure.Reduction
import Curvature.Initial.Continuity.Derivative
import Curvature.Initial.Continuity.Image

/-!
# Restricting the lapse equation at the two graph faces

Lemma 53.15 (`st:fe067-1:prefix-levels`).
Use uniqueness of the total derivative on the closed prefix.
The phase equation is only assumed there. Smoothness is used
on the open domain of the continued geometry.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial
open Parabolic.Graph (Label Ambient Φ)
open Continuity (box region Prefix box_unique box_mono)
open LocalLevels (lapse normal normalPart normalAction)
local notation "I" => 𝓘(ℝ,Ambient)
variable {b : ℝ} {f dt : Label → ℝ} (P : Prefix b f dt)

namespace Continuity.Prefix

include P in
theorem unique_region (hb : -2 < b) : UniqueDiffOn ℝ (region b f) := by
  refine (box_unique hb).image (f := Φ f)
    (f' := fderivWithin ℝ (Φ f) (box P.cap)) ?_ ?_
  · intro z hz
    exact ((P.graph_smooth.differentiableOn (by simp) z (box_mono P.le_cap hz)).hasFDerivWithinAt).mono
      (box_mono P.le_cap)
  · intro z hz
    exact Function.Surjective.denseRange fun v => ⟨_,P.inverse_direction hz v⟩

end Continuity.Prefix

namespace PrefixLevels

variable {g k : BilinearField 𝓘(ℝ,Ambient) Ambient}
    {O : Set Ambient} {u : Ambient → ℝ} (D : LocalLevels.Data g O u)

include D in
theorem normal_part_smooth
    (hk : Tensor.RegularOn (finBasis ℝ Ambient) ∞ (Tensor.ofFormField k) O) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (normalPart g k u) O := by
  refine (LocalLevels.Data.smooth_test_pair D.open_set hk D.smooth_normal D.smooth_normal).congr ?_
  intro r _
  letI := tangent_finite I r
  exact (Optical.bilinear_ofBilinear (k r).toBilinForm (LocalLevels.normal g u r) (LocalLevels.normal g u r)).symm

include P in
theorem phase_at (hb : -2 < b) (hO : region b f ⊆ O)
    (hk : Tensor.RegularOn (finBasis ℝ Ambient) ∞ (Tensor.ofFormField k) O)
    (eq : ∀ r ∈ region b f, D.mean r - normalPart g k u r = 1 - LocalLevels.lapse g u r)
    (s : ℝ) (x : LocalLevels.level O u s) (hx : x.val ∈ region b f) :
    D.mean x.val - normalPart g k u x.val = 1 - LocalLevels.lapse g u x.val ∧
    D.phaseOperator s (LocalLevels.lapse g u) x = D.phaseSource k x.val := by
  have he : EqOn (normalPart g k u) (fun r => D.mean r - (1-LocalLevels.lapse g u r)) (region b f) :=
    fun r hr => (by dsimp only; rw [← eq r hr,sub_sub_cancel])
  have hm := (D.smooth_mean.contMDiffAt (D.open_set.mem_nhds (hO hx))).mdifferentiableAt (by simp)
  have hl := (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds (hO hx))).mdifferentiableAt (by simp)
  have hn := ((normal_part_smooth D hk).contMDiffAt
    (D.open_set.mem_nhds (hO hx))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun r => 1-LocalLevels.lapse g u r) x.val :=
    (mdifferentiableAt_const (c := (1:ℝ))).sub hl
  have hu := P.unique_region hb x.val hx
  have hh : mvfderiv I (normalPart g k u) x.val =
      mvfderiv I (fun r => D.mean r - (1 - LocalLevels.lapse g u r)) x.val := by
    have H := mdifferentiableAt_iff_differentiableAt.mp hn
    have H' := mdifferentiableAt_iff_differentiableAt.mp (hm.sub hd)
    have h₀ : fderiv ℝ (normalPart g k u) x.val =
        fderiv ℝ (fun r => D.mean r - (1-LocalLevels.lapse g u r)) x.val :=
      (H.fderivWithin hu).symm.trans ((fderivWithin_congr he (he hx)).trans (H'.fderivWithin hu))
    ext v
    unfold mvfderiv
    rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h₀ v
  have ht : normalAction g u (normalPart g k u) x.val =
      normalAction g u D.mean x.val + normalAction g u (LocalLevels.lapse g u) x.val := by
    unfold normalAction Curvature.act
    rw [hh,mvfderiv_fun_sub hm hd,mvfderiv_fun_sub mdifferentiableAt_const hl,
      mvfderiv_const,zero_sub,sub_neg_eq_add,add_apply]
  refine ⟨eq _ hx,?_⟩
  rw [LocalLevels.Data.phaseOperator,LocalLevels.Data.phaseSource,ht,D.normal_mean_evolution]
  ring

end PrefixLevels
end Curvature.Initial
