import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Optical.NormalizedPhase.Velocity

/-!
# The slices of a normal product as Riemannian manifolds

For Lemmas `st:fd119-1:slab` and `st:fd119-1:cut-charts`. A smooth positive definite form
on ℝ³ has smooth components in every compatible chart. This applies to the metric `g(t)` at
each time of the product, including the attained endpoints.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase

open Angular (Space)
open Chart (Form Lin)

local notation "S" => 𝓘(ℝ,Space)

theorem chart_entries (χ : OpenPartialHomeomorph Space Space) (H : Space → Form Space)
    (y u v : Space) : Atlas.coefficients χ (fun x => H x) y u v =
      H (χ.symm y) (fderiv ℝ χ.symm y u) (fderiv ℝ χ.symm y v) := by
  rw [← mfderiv_eq_fderiv]
  rfl

theorem chart_symm_smooth {χ : OpenPartialHomeomorph Space Space}
    (hχ : χ ∈ maximalAtlas S ∞ Space) : ContDiffOn ℝ ∞ χ.symm χ.target ∧
      ContDiffOn ℝ ∞ (fderiv ℝ χ.symm) χ.target := by
  have hs : ContDiffOn ℝ ∞ χ.symm χ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hχ).contDiffOn
  exact ⟨hs,hs.fderiv_of_isOpen χ.open_target (by simp)⟩

theorem riemannian_of_smooth {H : Space → Form Space} (hH : ContDiff ℝ ∞ H)
    (hs : ∀ x v w, H x v w = H x w v) (hp : ∀ x v, v ≠ 0 → 0 < H x v v) :
    IsRiemannian S (fun x : Space => H x : BilinearField S Space) := by
  have hi (x : Space) : Function.Injective (H x) := fun u v huv => by
    by_contra hne
    have hz : H x (u - v) = 0 := by rw [map_sub,huv,sub_self]
    exact (hp x _ (sub_ne_zero.mpr hne)).ne' (DFunLike.congr_fun hz (u - v))
  refine ⟨smoothMetric_iff_entries.mpr ⟨hs,hi,fun χ hχ i j => ?_⟩,hp⟩
  obtain ⟨h0,h1⟩ := chart_symm_smooth hχ
  exact (((hH.comp_contDiffOn h0).clm_apply (h1.clm_apply contDiffOn_const)).clm_apply
    (h1.clm_apply contDiffOn_const)).congr fun y _ => chart_entries χ H y _ _

/-- The Riemannian metric `g(t)` on ℝ³ at each time of the interval. -/
theorem Product.slice_riemannian {τ m : ℝ} {I : Set ℝ} (P : Product τ m I) {t : ℝ}
    (ht : t ∈ I) : IsRiemannian S (fun x : Space => P.h (t,x) : BilinearField S Space) :=
  riemannian_of_smooth (H := fun x => P.h (t,x)) (P.smooth_h_ext.spatial ht)
    (fun x => P.h_symm (p := (t,x)) ⟨ht,mem_univ _⟩)
    fun x => P.h_pos (p := (t,x)) ⟨ht,mem_univ _⟩

end Curvature.Optical.NormalizedPhase
