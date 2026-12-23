import Curvature.Optical.Alignment.ListTrace
import Curvature.Strategy.Provisional.FaceCharts

/-!
# The leaf chart of a slice through a given section

Let `e` and `G` be global charts of a slice whose first coordinate is the value of the scalar w. The
transition `θ` of their labels on the level c is a diffeomorphism of the plane. The map
`Ξ(z,y) = e(z,θ(y))` is a leaf chart with `Ξ(c,y) = G(c,y)`. If the metric in e is `K²`-comparable
and the section metric of G on the level c is `K`-comparable, then `|Dθ a|²` lies between `K⁻³|a|²`
and `K³|a|²`, and the leaf chart has constant `K⁵`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Alignment

open Angular (Space)
open Optical.ShortNull (LeafChart)
open Strategy.Provisional (FaceLabels)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K : ℝ} {w : Space → ℝ} (G e : FaceLabels ≃ₘ[ℝ] Space)

/-- The first label of a point is the value of the scalar. -/
theorem level_symm (he : ∀ q, w (e q) = q.1) (x : Space) : (e.symm x).1 = w x :=
  (he (e.symm x)).symm.trans (congrArg w (e.apply_symm_apply x))

/-- The transition of the labels on the level c. -/
def labelShift (hG : ∀ q, w (G q) = q.1) (he : ∀ q, w (e q) = q.1) (c : ℝ) : R₂ ≃ₘ[ℝ] R₂ where
  toFun y := (e.symm (G (c,y))).2
  invFun z := (G.symm (e (c,z))).2
  left_inv y := by
    have h : ((c,(e.symm (G (c,y))).2) : FaceLabels) = e.symm (G (c,y)) :=
      Prod.ext ((level_symm e he _).trans (hG (c,y))).symm rfl
    change (G.symm (e (c,(e.symm (G (c,y))).2))).2 = y
    rw [h,e.apply_symm_apply,G.symm_apply_apply]
  right_inv z := by
    have h : ((c,(G.symm (e (c,z))).2) : FaceLabels) = G.symm (e (c,z)) :=
      Prod.ext ((level_symm G hG _).trans (he (c,z))).symm rfl
    change (e.symm (G (c,(G.symm (e (c,z))).2))).2 = z
    rw [h,G.apply_symm_apply,e.symm_apply_apply]
  contMDiff_toFun := (contDiff_snd.comp (e.symm.contDiff.comp
    (G.contDiff.comp (contDiff_prodMk_right c)))).contMDiff
  contMDiff_invFun := (contDiff_snd.comp (G.symm.contDiff.comp
    (e.contDiff.comp (contDiff_prodMk_right c)))).contMDiff

theorem labelShift_point (hG : ∀ q, w (G q) = q.1) (he : ∀ q, w (e q) = q.1) (c : ℝ) (y : R₂) :
    e (c,labelShift G e hG he c y) = G (c,y) := by
  have h : ((c,(e.symm (G (c,y))).2) : FaceLabels) = e.symm (G (c,y)) :=
    Prod.ext ((level_symm e he _).trans (hG (c,y))).symm rfl
  exact (congrArg e h).trans (e.apply_symm_apply _)

/-- The diffeomorphism `(z,y) ↦ e(z,θ(y))`. -/
def shiftMap (θ : R₂ ≃ₘ[ℝ] R₂) : Diffeomorph 𝓘(ℝ,ℝ × R₂) (𝓡 3) (ℝ × R₂) Space ∞ where
  toFun z := e (z.1,θ z.2)
  invFun p := ((e.symm p).1,θ.symm (e.symm p).2)
  left_inv z := by
    change ((e.symm (e (z.1,θ z.2))).1,θ.symm (e.symm (e (z.1,θ z.2))).2) = z
    rw [e.symm_apply_apply]
    exact Prod.ext rfl (θ.symm_apply_apply _)
  right_inv p := by
    change e ((e.symm p).1,θ (θ.symm (e.symm p).2)) = p
    rw [θ.apply_symm_apply]
    exact e.apply_symm_apply p
  contMDiff_toFun := (e.contDiff.comp
    (contDiff_fst.prodMk (θ.contDiff.comp contDiff_snd))).contMDiff
  contMDiff_invFun := ((contDiff_fst.comp e.symm.contDiff).prodMk
    (θ.symm.contDiff.comp (contDiff_snd.comp e.symm.contDiff))).contMDiff

theorem shiftMap_deriv (θ : R₂ ≃ₘ[ℝ] R₂) (z u : ℝ × R₂) :
    (mfderiv 𝓘(ℝ,ℝ × R₂) (𝓡 3) (shiftMap e θ) z u : Space) =
      fderiv ℝ e (z.1,θ z.2) (u.1,fderiv ℝ θ z.2 u.2) := by
  have h₁ := ((θ.contDiff.differentiable (by simp)) z.2).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := R₂))
  have h₂ := (((e.contDiff.differentiable (by simp)) (z.1,θ z.2)).hasFDerivAt.comp z
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := R₂)).prodMk h₁)).fderiv
  exact (congrArg (fun L : ℝ × R₂ →L[ℝ] Space => L u) mfderiv_eq_fderiv).trans
    (DFunLike.congr_fun h₂ u)

/-- The leaf chart of the slice through the section `G(c,·)`, with constant `K⁵`. -/
def sliceLeaf {g : BilinearField (𝓡 3) Space} (hg : IsRiemannian (𝓡 3) g) (hK : 1 ≤ K)
    (hG : ∀ q, w (G q) = q.1) (he : ∀ q, w (e q) = q.1)
    (hb : ∀ q u : FaceLabels, (K^2)⁻¹ * (u.1^2 + ‖u.2‖^2) ≤
        CoordinateDensity.form (d := 3) g (e q) (fderiv ℝ e q u) (fderiv ℝ e q u) ∧
      CoordinateDensity.form (d := 3) g (e q) (fderiv ℝ e q u) (fderiv ℝ e q u) ≤
        K^2 * (u.1^2 + ‖u.2‖^2)) (c : ℝ)
    (hX : ∀ y a : R₂, K⁻¹ * ‖a‖^2 ≤ CoordinateDensity.form (d := 3) g (G (c,y))
        (fderiv ℝ G (c,y) (0,a)) (fderiv ℝ G (c,y) (0,a)) ∧
      CoordinateDensity.form (d := 3) g (G (c,y)) (fderiv ℝ G (c,y) (0,a))
        (fderiv ℝ G (c,y) (0,a)) ≤ K * ‖a‖^2) :
    LeafChart (𝓡 3) g w (K^5) where
  riemannian := hg
  one_le := one_le_pow₀ hK
  map := shiftMap e (labelShift G e hG he c)
  level z := he _
  bounds z u := by
    have hK₀ : 0 < K := one_pos.trans_le hK
    let θ := labelShift G e hG he c
    let a := fderiv ℝ θ z.2 u.2
    have hd : fderiv ℝ e (c,θ z.2) (0,a) = fderiv ℝ G (c,z.2) (0,u.2) := by
      have h₁ := ((e.contDiff.differentiable (by simp)) (c,θ z.2)).hasFDerivAt.comp z.2
        ((hasFDerivAt_const c z.2).prodMk
          ((θ.contDiff.differentiable (by simp)) z.2).hasFDerivAt)
      have h₂ := ((G.contDiff.differentiable (by simp)) (c,z.2)).hasFDerivAt.comp z.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) c z.2)
      have h : (fun y => e (c,θ y)) = fun y => G (c,y) :=
        funext fun y => labelShift_point G e hG he c y
      exact DFunLike.congr_fun ((h₁.congr_of_eventuallyEq (.of_eq h.symm)).unique h₂) u.2
    have hp : e (c,θ z.2) = G (c,z.2) := labelShift_point G e hG he c z.2
    have h₁ := hb (c,θ z.2) (0,a)
    have h₂ := hX z.2 u.2
    rw [hd,hp] at h₁
    simp only [zero_pow two_ne_zero,zero_add] at h₁
    have hu : ‖a‖^2 ≤ K^3 * ‖u.2‖^2 := by
      have h := h₁.1.trans h₂.2
      rw [inv_mul_le_iff₀ (by positivity)] at h
      exact h.trans_eq (by ring)
    have hl : ‖u.2‖^2 ≤ K^3 * ‖a‖^2 := by
      have h := h₂.1.trans h₁.2
      rw [inv_mul_le_iff₀ hK₀] at h
      exact h.trans_eq (by ring)
    have h₃ := hb (z.1,θ z.2) (u.1,a)
    have hK₃ : 1 ≤ K^3 := one_le_pow₀ hK
    have he' : (mfderiv 𝓘(ℝ,ℝ × R₂) (𝓡 3) (shiftMap e θ) z u : Space) =
        fderiv ℝ e (z.1,θ z.2) (u.1,a) := shiftMap_deriv e θ z u
    change (K^5)⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ CoordinateDensity.form (d := 3) g (e (z.1,θ z.2))
        (mfderiv 𝓘(ℝ,ℝ × R₂) (𝓡 3) (shiftMap e θ) z u : Space)
        (mfderiv 𝓘(ℝ,ℝ × R₂) (𝓡 3) (shiftMap e θ) z u : Space) ∧
      CoordinateDensity.form (d := 3) g (e (z.1,θ z.2))
        (mfderiv 𝓘(ℝ,ℝ × R₂) (𝓡 3) (shiftMap e θ) z u : Space)
        (mfderiv 𝓘(ℝ,ℝ × R₂) (𝓡 3) (shiftMap e θ) z u : Space) ≤ K^5 * (u.1^2 + ‖u.2‖^2)
    rw [he']
    refine ⟨le_trans ?_ h₃.1,h₃.2.trans ?_⟩
    · rw [inv_mul_le_iff₀ (by positivity)]
      have h : K^5 * ((K^2)⁻¹ * (u.1^2 + ‖a‖^2)) = K^3 * u.1^2 + K^3 * ‖a‖^2 := by
        field_simp
      rw [h]
      nlinarith [sq_nonneg u.1]
    · have h : K^5 * (u.1^2 + ‖u.2‖^2) = K^2 * (K^3 * u.1^2 + K^3 * ‖u.2‖^2) := by ring
      rw [h]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ hu) (by positivity)
      nlinarith [sq_nonneg u.1]

theorem sliceLeaf_point {g : BilinearField (𝓡 3) Space} (hg : IsRiemannian (𝓡 3) g) (hK : 1 ≤ K)
    (hG : ∀ q, w (G q) = q.1) (he : ∀ q, w (e q) = q.1) (hb) (c : ℝ) (hX) (y : R₂) :
    (sliceLeaf G e hg hK hG he hb c hX).map (c,y) = G (c,y) := labelShift_point G e hG he c y

end Curvature.Optical.Alignment
