import Curvature.Angular.Arc.Chords
import Curvature.Optical.NormalizedPhase.RayBounds

/-!
# The angular map into a metric sphere

For Theorem `st:active-optical:ray-chart:quantitative`. A linear isometry of the slice metric
`g_p` with the Euclidean metric identifies its unit sphere with `𝕊²`. The differential of
`ω ↦ V(p,ω)` is `v ↦ W_v`, whose length is controlled by the angular Gram form, so the chord
lemma gives a diffeomorphism onto the unit sphere and both chord bounds.
-/

open Filter Set Manifold Module
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt identifyPlane identifyPlane_coe tangentIncl)
open NormalData (Event Family)
open Dispersive (angularD angularD_apply)

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family} {p : Event} (hp : p ∈ P.slab)
include hp

/-- A field which is smooth in all charts of the angles is smooth on the sphere. -/
theorem Product.angle_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → Sphere → F} (hf : ∀ θ, (P.patch θ).Smooth fun q => f q.1 (angle θ q.2)) :
    ContMDiff (𝓡 2) 𝓘(ℝ,F) ∞ (f p) := fun θ => by
  have hc : ContDiff ℝ ∞ (fun y : ChartPlane => (p,y)) := contDiff_const.prodMk contDiff_id
  have hd : ContDiffOn ℝ ∞ (fun y => f p (angle θ y)) (extChartAt (𝓡 2) θ).target :=
    ContDiffOn.comp (g := fun q : Event × ChartPlane => f q.1 (angle θ q.2)) (t := (P.patch θ).R)
      (hf θ) hc.contDiffOn fun y hy => (P.mem_patch θ).mpr ⟨hp,hy⟩
  have ha := hd.contDiffAt ((isOpen_extChartAt_target (I := 𝓡 2) θ).mem_nhds
    (mem_extChartAt_target θ))
  exact (ha.contMDiffAt.comp θ (contMDiffAt_extChartAt (n := ∞))).congr_of_eventuallyEq
    (Product.chart_eventually θ f p)

/-- The slice metric at a point is linearly isometric to the Euclidean metric. -/
theorem Product.exists_isometry : ∃ A : Space ≃L[ℝ] Space, ∀ v w, ⟪A v,A w⟫ = P.h p v w := by
  obtain ⟨e,he⟩ := exists_ortho_frame (B := (P.h p).toBilinForm) (P.h_symm hp) (P.h_pos hp)
    (finrank_euclideanSpace_fin : finrank ℝ Space = 3)
  have he' : ∀ i k, P.h p (e i) (e k) = if i = k then 1 else 0 := he
  refine ⟨(e.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm).toContinuousLinearEquiv,
    fun v w => ?_⟩
  rw [pair_expansion he' v w,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← repr_eq he' v i,← repr_eq he' w i]
  exact mul_comm _ _

/-- `V(p,·)` is a diffeomorphism onto the unit sphere of `g_p`, with chord bounds of constant e. -/
theorem Phase.sphere (h : Phase P U) {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1)
    (hG : ∀ θ, P.gramDefect U p θ ≤ e) :
    (∀ A : Space ≃L[ℝ] Space, (∀ v w, ⟪A v,A w⟫ = P.h p v w) →
      ∃ d : Sphere ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Sphere, ∀ θ, (d θ).val = A (P.V U p θ)) ∧
    ∀ θ ν : Sphere, (1 - e) * ‖θ.val - ν.val‖ ≤ P.length p (P.V U p θ - P.V U p ν) ∧
      P.length p (P.V U p θ - P.V U p ν) ≤ (1 + e) * ‖θ.val - ν.val‖ := by
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (P.V U p) := Product.angle_smooth hp h.smooth_V
  have key (A : Space ≃L[ℝ] Space) (hA : ∀ v w, ⟪A v,A w⟫ = P.h p v w) :
      ∃ d : Sphere ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Sphere, (∀ θ, (d θ).val = A (P.V U p θ)) ∧
        ∀ θ ν : Sphere, (1 - e) * ‖θ.val - ν.val‖ ≤ ‖(d θ).val - (d ν).val‖ ∧
          ‖(d θ).val - (d ν).val‖ ≤ (1 + e) * ‖θ.val - ν.val‖ := by
    have hm (θ : Sphere) : A (P.V U p θ) ∈ Metric.sphere (0:Space) 1 := by
      rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        ← real_inner_self_eq_norm_sq,hA,h.V_unit hp,one_pow]
    have hc : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (A ∘ P.V U p) := A.contDiff.contMDiff.comp hs
    let f : Sphere → Sphere := codRestrict (A ∘ P.V U p) _ hm
    have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f := hc.codRestrict_sphere hm
    have hd (θ : Sphere) (v : TangentSpace (𝓡 2) θ) :
        tangentIncl (f θ) (mfderiv (𝓡 2) (𝓡 2) f θ v) = A (P.W U p θ (identifyPlane θ v)) := by
      have h2 := mfderiv_comp_apply θ
        ((contMDiff_coe_sphere (f θ)).mdifferentiableAt (n := ∞) (by simp))
        ((hf θ).mdifferentiableAt (by simp)) v
      have h3 := mfderiv_comp_apply θ (A.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((hs θ).mdifferentiableAt (by simp)) v
      refine h2.symm.trans (h3.trans ?_)
      rw [mfderiv_eq_fderiv,A.fderiv,Product.W,angularD_apply]
      rfl
    have hb (θ : Sphere) (v : TangentSpace (𝓡 2) θ) : (1 - e) * ‖tangentIncl θ v‖ ≤
        ‖tangentIncl (f θ) (mfderiv (𝓡 2) (𝓡 2) f θ v)‖ ∧
        ‖tangentIncl (f θ) (mfderiv (𝓡 2) (𝓡 2) f θ v)‖ ≤ (1 + e) * ‖tangentIncl θ v‖ := by
      let w := identifyPlane θ v
      have hn : ‖tangentIncl θ v‖ = ‖w‖ := rfl
      have ha : ‖A (P.W U p θ w)‖^2 = P.G U p θ w w := by
        rw [← real_inner_self_eq_norm_sq,hA]
        rfl
      have hg := (Product.gramDefect_apply (P := P) (U := U) (p := p) w w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG θ) (norm_nonneg w))
          (norm_nonneg w))
      rw [real_inner_self_eq_norm_sq,← ha,abs_le] at hg
      rw [hd,hn]
      have hw := norm_nonneg w
      have hv := norm_nonneg (A (P.W U p θ w))
      constructor
      · refine le_of_sq_le_sq ?_ hv
        nlinarith [mul_nonneg h0 (sq_nonneg ‖w‖),mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1.le))
          (sq_nonneg ‖w‖)]
      · refine le_of_sq_le_sq ?_ (by positivity)
        nlinarith [mul_nonneg h0 (sq_nonneg ‖w‖),mul_nonneg (mul_nonneg h0 h0) (sq_nonneg ‖w‖)]
    obtain ⟨⟨d,hd⟩,hch⟩ := Angular.sphere_chords hf h0 h1 hb
    have he (θ : Sphere) : d θ = f θ := congrFun hd θ
    exact ⟨d,fun θ => congrArg Subtype.val (he θ),fun θ ν => by rw [he,he]; exact hch θ ν⟩
  refine ⟨fun A hA => ?_,?_⟩
  · obtain ⟨d,hd,-⟩ := key A hA
    exact ⟨d,hd⟩
  obtain ⟨A,hA⟩ := Product.exists_isometry hp
  obtain ⟨d,hd,hc⟩ := key A hA
  intro θ ν
  have he : ‖(d θ).val - (d ν).val‖ = P.length p (P.V U p θ - P.V U p ν) := by
    rw [hd,hd,← map_sub,Product.length,← hA,real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [← he]
  exact hc θ ν

end Curvature.Optical.NormalizedPhase
