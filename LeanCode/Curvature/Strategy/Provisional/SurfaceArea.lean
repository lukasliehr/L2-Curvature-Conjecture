import Curvature.Measure.CoordinateDensity
import Curvature.Optical.Buffer.LevelArea

/-!
# Induced area in a transported plane

Lemma `st:fd152-3:area`. A diffeomorphism `Φ : ℝ × Y → ℝ³` maps `{z} × Y` onto the level `z` of the
first component of `Φ⁻¹`, a regular level and hence an embedded surface. Its induced area is the
image of `√det γ dy`, where `γ` is the metric pulled back by `Φ(z,·)`. If the differentials of `Φ`
and of its inverse are at most `D` and `Λ⁻¹I ≤ g ≤ ΛI`, then `γ` is comparable to the inner product
of `Y` with the constant `ΛD²`, and so is the density.
-/

open MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space)
open Coarea (RegularLevel)
open Optical.Buffer (areaMatrix areaMatrix_apply areaMatrix_isometry)

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y]

/-- The area density of a form on a Euclidean plane which is comparable to the inner product. -/
theorem plane_density_bounds (b : OrthonormalBasis (Fin 2) ℝ V) {F : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : ∀ v w, F v w = F w v) {C : ℝ} (hC : 1 ≤ C)
    (hF : ∀ v, C⁻¹ * ‖v‖^2 ≤ F v v ∧ F v v ≤ C * ‖v‖^2) :
    C⁻¹ ≤ √(Matrix.of fun i k => F (b i) (b k)).det ∧
      √(Matrix.of fun i k => F (b i) (b k)).det ≤ C := by
  let ψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := b.repr.symm.toContinuousLinearEquiv
  let h : BilinearField (𝓡 2) (CoordinateDensity.X 2) := fun _ => F.bilinearComp ψ ψ
  have hb : CoordinateDensity.Comparable h C := fun _ v => by
    have k := hF (ψ v)
    rwa [show ‖ψ v‖ = ‖v‖ from b.repr.symm.norm_map v] at k
  have h₁ := (CoordinateDensity.matrix_bounds (h := h) (fun _ v w => hs (ψ v) (ψ w)) hC hb 0).1
  have h₂ : CoordinateDensity.matrix h 0 = Matrix.of fun i k => F (b i) (b k) := by
    ext i k
    rw [CoordinateDensity.matrix_apply]
    change F (b.repr.symm (EuclideanSpace.single i 1)) (b.repr.symm (EuclideanSpace.single k 1)) = _
    rw [b.repr_symm_single,b.repr_symm_single]
    rfl
  have e₁ : C ^ (-((2:ℕ):ℝ)/2) = C⁻¹ := by
    rw [show -((2:ℕ):ℝ)/2 = -1 by norm_num,Real.rpow_neg_one]
  have e₂ : C ^ (((2:ℕ):ℝ)/2) = C := by
    rw [show ((2:ℕ):ℝ)/2 = 1 by norm_num,Real.rpow_one]
  rwa [CoordinateDensity.density,h₂,e₁,e₂] at h₁

section Surface

variable (Φ : (ℝ × Y) ≃ₘ[ℝ] Space)

theorem fderiv_symm_fderiv (q w : ℝ × Y) : fderiv ℝ Φ.symm (Φ q) (fderiv ℝ Φ q w) = w := by
  have h := fderiv_comp q (Φ.symm.contDiff.differentiable (by simp) (Φ q))
    (Φ.contDiff.differentiable (by simp) q)
  rw [show (Φ.symm : Space → ℝ × Y) ∘ Φ = id from funext Φ.symm_apply_apply,fderiv_id] at h
  exact (DFunLike.congr_fun h w).symm

/-- The first component of the inverse is regular on `ℝ³`. -/
theorem regular_first {g : BilinearField 𝓘(ℝ,Space) Space} (hg : IsRiemannian 𝓘(ℝ,Space) g) :
    RegularLevel g univ fun x => (Φ.symm x).1 where
  dimension := by simp
  metric := hg
  open_set := isOpen_univ
  smooth := (contDiff_fst.comp Φ.symm.contDiff).contMDiff.contMDiffOn
  regular x _ h₀ := by
    let v : Space := fderiv ℝ Φ (Φ.symm x) (1,0)
    have h : fderiv ℝ (fun x => (Φ.symm x).1) x v = 0 := by
      rw [← mfderiv_eq_fderiv]
      exact DFunLike.congr_fun h₀ v
    have k := fderiv_symm_fderiv Φ (Φ.symm x) (1,0)
    rw [Φ.apply_symm_apply] at k
    rw [(Φ.symm.contDiff.differentiable (by simp) x).hasFDerivAt.fst.fderiv] at h
    exact one_ne_zero ((congrArg Prod.fst k).symm.trans h)

/-- The level is the image of the plane. -/
theorem level_eq_range (z : ℝ) :
    RegularLevel.level univ (fun x => (Φ.symm x).1) z = range fun y => Φ (z,y) := by
  ext x
  refine ⟨fun hx => ⟨(Φ.symm x).2,?_⟩,?_⟩
  · rw [← hx.2]
    exact Φ.apply_symm_apply x
  · rintro ⟨y,rfl⟩
    exact ⟨mem_univ _,congrArg Prod.fst (Φ.symm_apply_apply (z,y))⟩

theorem hasFDerivAt_plane (z : ℝ) (y : Y) : HasFDerivAt (fun y => Φ (z,y))
    ((fderiv ℝ Φ (z,y)).comp (ContinuousLinearMap.inr ℝ ℝ Y)) y :=
  (Φ.contDiff.differentiable (by simp) (z,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right z y)

variable {g : BilinearField 𝓘(ℝ,Space) Space} (hg : IsRiemannian 𝓘(ℝ,Space) g)
    (b : OrthonormalBasis (Fin 2) ℝ Y)

/-- The induced area of the surface is the image of `√det γ dy`. -/
theorem plane_area [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] (z : ℝ) :
    ((regular_first Φ hg).area z).map Subtype.val =
      (volume.withDensity fun y => ENNReal.ofReal
        √(areaMatrix g (fun y => Φ (z,y)) univ b y).det).map fun y => Φ (z,y) := by
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] Y := b.repr.symm
  let e : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] Space :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ψ.toContinuousLinearEquiv).toDiffeomorph.trans Φ
  have he (w) : (Φ.symm (e w)).1 = w.1 := congrArg Prod.fst (Φ.symm_apply_apply (w.1,ψ w.2))
  have hd : Differentiable ℝ fun y => Φ (z,y) := fun y => (hasFDerivAt_plane Φ z y).differentiableAt
  have hb : b.map b.repr = EuclideanSpace.basisFun (Fin 2) ℝ := DFunLike.ext _ _ fun i => by
    rw [OrthonormalBasis.map_apply,b.repr_self,EuclideanSpace.basisFun_apply]
  have hm (w : EuclideanSpace ℝ (Fin 2)) : areaMatrix g (fun y => e (z,y)) univ
      (EuclideanSpace.basisFun (Fin 2) ℝ) w = areaMatrix g (fun y => Φ (z,y)) univ b (ψ w) := by
    have k := areaMatrix_isometry g hd b.repr b (ψ w)
    rw [hb,b.repr.apply_symm_apply] at k
    exact k
  have hψ : MeasurePreserving ψ volume volume := ψ.measurePreserving
  have hφ : Measurable fun y => Φ (z,y) := hd.continuous.measurable
  rw [Optical.Buffer.level_area (regular_first Φ hg) e he z]
  simp only [hm]
  change Measure.map ((fun y => Φ (z,y)) ∘ ψ) _ = _
  rw [← Measure.map_map hφ hψ.measurable]
  congr 1
  ext A hA
  rw [Measure.map_apply hψ.measurable hA,withDensity_apply _ (hψ.measurable hA),
    withDensity_apply _ hA]
  exact hψ.setLIntegral_comp_preimage_emb ψ.toHomeomorph.measurableEmbedding
    (fun y => ENNReal.ofReal √(areaMatrix g (fun y => Φ (z,y)) univ b y).det) A

/-- The surface `Φ({z} × Y)` is embedded and its induced area has a density between `(ΛD²)⁻¹` and
`ΛD²` with respect to the Lebesgue measure of `Y`. The norms are Euclidean on `ℝ × Y` and `ℝ³`. -/
theorem transported_plane_area [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    {Λ D : ℝ} (hΛ : 1 ≤ Λ) (hD : 1 ≤ D)
    (hb : ∀ x v : Space, Λ⁻¹ * ‖v‖^2 ≤ g x v v ∧ g x v v ≤ Λ * ‖v‖^2)
    (hΦ : ∀ q w, ‖fderiv ℝ Φ q w‖ ≤ D * ‖WithLp.toLp 2 w‖)
    (hΦ' : ∀ x v, ‖WithLp.toLp 2 (fderiv ℝ Φ.symm x v)‖ ≤ D * ‖v‖) (z : ℝ) :
    RegularLevel.level univ (fun x => (Φ.symm x).1) z = range (fun y => Φ (z,y)) ∧
    IsEmbeddedSlice (V := Space) ℝ (RegularLevel.Free Space)
      (RegularLevel.level univ (fun x => (Φ.symm x).1) z) ∧
    ((regular_first Φ hg).area z).map Subtype.val =
      (volume.withDensity fun y => ENNReal.ofReal
        √(areaMatrix g (fun y => Φ (z,y)) univ b y).det).map (fun y => Φ (z,y)) ∧
    ∀ y, (Λ*D^2)⁻¹ ≤ √(areaMatrix g (fun y => Φ (z,y)) univ b y).det ∧
      √(areaMatrix g (fun y => Φ (z,y)) univ b y).det ≤ Λ*D^2 := by
  refine ⟨level_eq_range Φ z,(regular_first Φ hg).embedded z,plane_area Φ hg b z,fun y => ?_⟩
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let L : Y →L[ℝ] Space := (fderiv ℝ Φ (z,y)).comp (ContinuousLinearMap.inr ℝ ℝ Y)
  let G : Space →L[ℝ] Space →L[ℝ] ℝ := g (Φ (z,y))
  have hn (w : Y) : ‖WithLp.toLp 2 ((0:ℝ),w)‖ = ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hL (w : Y) : ‖L w‖ ≤ D * ‖w‖ := (hΦ (z,y) (0,w)).trans_eq (congrArg (D * ·) (hn w))
  have hL' (w : Y) : ‖w‖ ≤ D * ‖L w‖ := by
    have k := hΦ' (Φ (z,y)) (L w)
    rwa [show fderiv ℝ Φ.symm (Φ (z,y)) (L w) = (0,w) from fderiv_symm_fderiv Φ (z,y) (0,w),
      hn] at k
  have h₁ := plane_density_bounds b (F := G.bilinearComp L L) (C := Λ*D^2)
    (fun v w => hg.symm _ _ _) (one_le_mul_of_one_le_of_one_le hΛ (one_le_pow₀ hD)) fun w => ?_
  · have h₂ : areaMatrix g (fun y => Φ (z,y)) univ b y =
        Matrix.of fun i k => G.bilinearComp L L (b i) (b k) := by
      ext i k
      rw [areaMatrix_apply,(hasFDerivAt_plane Φ z y).fderiv]
      rfl
    rwa [h₂]
  · change _ ≤ G (L w) (L w) ∧ G (L w) (L w) ≤ _
    obtain ⟨k₁,k₂⟩ := hb (Φ (z,y)) (L w)
    constructor
    · refine le_trans ?_ k₁
      rw [mul_inv,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΛ₀.le)
      rw [inv_mul_le_iff₀ (by positivity),← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL' w) 2
    · refine k₂.trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL w) 2) hΛ₀.le

end Surface

end Curvature.Strategy.Provisional
