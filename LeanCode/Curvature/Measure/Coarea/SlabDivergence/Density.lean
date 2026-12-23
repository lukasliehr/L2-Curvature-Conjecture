import Curvature.Measure.Coarea.Temporal.Density
import Curvature.Measure.Coarea.HalfSpaceFlux
import Curvature.Geometry.TimeCut.Chart

/-!
# The density at a cap and the flux through the half-space

Step 3 of `st:coarea:slab-divergence`. In a boundary chart the differential
of the clock at a cap is `c dz₀`. Block elimination gives the density of the
slab as `|c| n` times the density of the cap. The coordinate flux lemma is
rewritten for the range of the model with four coordinates.
-/

open Filter MeasureTheory Set Module Manifold Matrix
open scoped ENNReal Manifold Topology ContDiff Matrix
noncomputable section

namespace Curvature.Coarea

open Chart
open Harmonic (X)

section Linear

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem schur_first {G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ}
    (hs : ∀ i j, G i j = G j i) (hg : IsUnit G) (hq : IsUnit G.toBlocks₂₂) :
    G.det = G.toBlocks₂₂.det * (G⁻¹ (.inl ()) (.inl ()))⁻¹ := by
  have he : G.toBlocks₂₁ᵀ = G.toBlocks₁₂ := by
    ext i j
    exact hs _ _
  have hb : fromBlocks G.toBlocks₁₁ G.toBlocks₂₁ᵀ G.toBlocks₂₁ G.toBlocks₂₂ = G := by
    rw [he,fromBlocks_toBlocks]
  obtain ⟨_,hd,hi⟩ := block_elimination hq (hb.symm ▸ hg : IsUnit
    (fromBlocks G.toBlocks₁₁ G.toBlocks₂₁ᵀ G.toBlocks₂₁ G.toBlocks₂₂))
  rw [hb] at hd hi
  have ht := congrArg Matrix.det hi
  rw [Matrix.det_unique,Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at ht
  change G⁻¹ (.inl ()) (.inl ()) = _ at ht
  rw [ht,inv_inv]
  exact hd

/-- The density of a form whose dual vector to the first coordinate is timelike. -/
theorem cap_density (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)
    (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × V)) {B : Form E} (hs : ∀ u v, B u v = B v u)
    (hi : B.IsInvertible) {w : E} {c n : ℝ} (hc : c ≠ 0) (hn : 0 < n)
    (hw : ∀ u, B w u = c * (TemporalChart.split e u).1) (hq : B w w = -(n ^ 2)⁻¹)
    (hp : ∀ u : V, u ≠ 0 → 0 < B ((TemporalChart.split e).symm (0,u))
      ((TemporalChart.split e).symm (0,u))) :
    metricDensity a B = |c| * n * metricDensity b (pullForm
      ((TemporalChart.split e).symm.toContinuousLinearMap.comp (.inr ℝ ℝ V)) B) := by
  let f := TemporalChart.frame e b
  let G := gram B f.toBasis
  let C : Form V := pullForm
    ((TemporalChart.split e).symm.toContinuousLinearMap.comp (.inr ℝ ℝ V)) B
  have hC (u v : V) : C u v = B ((TemporalChart.split e).symm (0,u))
    ((TemporalChart.split e).symm (0,v)) := rfl
  have he : G.toBlocks₂₂ = gram C b.toBasis := by
    ext i k
    change G (.inr i) (.inr k) = _
    unfold G f
    rw [Chart.gram_apply,Chart.gram_apply,OrthonormalBasis.coe_toBasis,
      TemporalChart.frame_space,TemporalChart.frame_space,hC]
    rfl
  have hs' (i j) : G i j = G j i := by
    unfold G
    rw [Chart.gram_apply,Chart.gram_apply,hs]
  have hg : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (gram_det_ne_zero hi _))
  have hd : 0 < (gram C b.toBasis).det :=
    gram_det_positive b.toBasis _ (fun _ _ => hs _ _) fun u hu => hp u hu
  have hq' : IsUnit G.toBlocks₂₂ := by
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne')
  have hm : IsMetricOn (fun _ : E => B) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ _ _ => hs _ _,fun _ _ => hi⟩
  have h₁ := hm.coord_inverse_gram (mem_univ 0) f.toBasis w (.inl ())
  rw [TemporalChart.frame_repr] at h₁
  simp only [OrthonormalBasis.coe_toBasis,hw,Fintype.sum_sum_type,f,TemporalChart.frame_space,
    show (default : Unit) = () from rfl,TemporalChart.frame_time,
    (TemporalChart.split e).apply_symm_apply,mul_zero,Finset.sum_const_zero,add_zero,
    Fintype.sum_unique,mul_one] at h₁
  change _ = G⁻¹ (.inl ()) (.inl ()) * c at h₁
  rw [hw,h₁] at hq
  have h₂ : (G⁻¹ (.inl ()) (.inl ()))⁻¹ = -(c * n) ^ 2 := by
    rw [inv_eq_iff_eq_inv]
    field_simp
    field_simp at hq
    linarith
  rw [metricDensity_basis a f,metricDensity,schur_first hs' hg hq',he,h₂,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg (c * n)),Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_pos hn,mul_comm]
  rfl

end Linear

section Pack

open TimeCut (pack)

/-- The splitting of the four-dimensional model into its first coordinate and the rest. -/
def packIso : TimeCut.Model ≃ₗᵢ[ℝ] WithLp 2 (ℝ × X) where
  toLinearEquiv := pack.symm.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (ℝ × X)).symm
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    rfl

theorem packIso_symm (y : ℝ × X) : (TemporalChart.split packIso).symm y = pack y := rfl

theorem packIso_split (x : TimeCut.Model) : TemporalChart.split packIso x = pack.symm x := rfl

theorem pack_volume : MeasurePreserving pack (volume.prod volume) volume :=
  (TemporalChart.split_volume packIso).symm
    (TemporalChart.split packIso).toHomeomorph.toMeasurableEquiv

theorem pack_zero (y : ℝ × X) : pack y 0 = y.1 := rfl

theorem pack_first : pack (1,0) = EuclideanSpace.single (0 : Fin 4) 1 := by
  ext i
  cases i using Fin.cases <;> simp [pack]

theorem pack_succ (i : Fin 3) : pack (0,EuclideanSpace.single i 1) =
    EuclideanSpace.single i.succ 1 := by
  ext k
  cases k using Fin.cases <;> simp [pack,Fin.succ_ne_zero]

theorem pack_preimage : pack ⁻¹' range (𝓡∂ 4) = HalfLine.right.set ×ˢ univ := by
  ext y
  rw [mem_preimage,range_modelWithCornersEuclideanHalfSpace,mem_prod,and_iff_left (mem_univ _)]
  rfl

/-- The flux of a compactly supported C¹ field through the boundary of the half-space. -/
theorem half_space_flux {F : TimeCut.Model → TimeCut.Model} (hF : ContDiffOn ℝ 1 F (range (𝓡∂ 4)))
    {K : Set TimeCut.Model} (hK : IsCompact K) (h₀ : ∀ z ∉ K, F z = 0) :
    Integrable (fun y : X => F (pack (0,y)) 0) ∧
    ∫ z in range (𝓡∂ 4), traceL (fderivWithin ℝ F (range (𝓡∂ 4)) z) =
      -∫ y : X, F (pack (0,y)) 0 := by
  let G (i : Fin 4) (p : ℝ × X) : ℝ := F (pack p) i
  let Q := HalfLine.right.set ×ˢ (univ : Set X)
  have hs : MapsTo pack Q (range (𝓡∂ 4)) := fun p hp => by
    rw [← mem_preimage,pack_preimage]
    exact hp
  have hG₀ : ContDiffOn ℝ 1 (F ∘ pack) Q := hF.comp pack.contDiff.contDiffOn hs
  have hG (i) : ContDiffOn ℝ 1 (G i) Q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hG₀
  have hK' : IsCompact (pack ⁻¹' K) := pack.toHomeomorph.isCompact_preimage.mpr hK
  obtain ⟨-,h₁,h₂⟩ := coordinate_flux HalfLine.right hG hK'
    fun i p _ hp => by simp only [G,h₀ _ hp]; rfl
  refine ⟨h₁ 0 0 (mem_Ici.mpr le_rfl),?_⟩
  have hd (i) {p : ℝ × X} (hp : p ∈ Q) (v : ℝ × X) : fderivWithin ℝ (G i) Q p v =
      fderivWithin ℝ F (range (𝓡∂ 4)) (pack p) (pack v) i := by
    have hu : UniqueDiffWithinAt ℝ Q p := (HalfLine.right.uniqueDiff.prod uniqueDiffOn_univ) p hp
    have h₃ := ((hF.differentiableOn one_ne_zero) _ (hs hp)).hasFDerivWithinAt
    have h₄ := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p
      (h₃.comp p pack.hasFDerivAt.hasFDerivWithinAt hs)
    rw [show fderivWithin ℝ (G i) Q p = _ from h₄.fderivWithin hu]
    rfl
  have hr : (volume.restrict HalfLine.right.set).prod (volume : Measure X) =
      (volume.prod volume).restrict Q := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [← pack_volume.setIntegral_preimage_emb pack.toHomeomorph.measurableEmbedding,pack_preimage]
  rw [hr] at h₂
  have hq : MeasurableSet Q := HalfLine.right.closed.measurableSet.prod MeasurableSet.univ
  refine (setIntegral_congr_fun hq fun p hp => ?_).trans (h₂.trans ?_)
  · rw [traceL_eq_sum _ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,Fin.sum_univ_succ,hd 0 hp,
      pack_first]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · simp
    · rw [hd i.succ hp,pack_succ]
      simp
  · simp [HalfLine.sign,G]

end Pack

end Curvature.Coarea
