import Curvature.Measure.Coarea.LevelDensity
import Curvature.Measure.ChartDensity

/-!
# The volume in a chart containing a level function

Item (6) of `st:a17-transport-cap:background`. The level density lemma for one function gives
`|det G| = b² det γ`, where `b` is the reciprocal length of the differential of the first
coordinate and `γ` is the block of the two remaining directions.
-/

open Matrix MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.TransportCap.Background
open Chart Coarea

variable {E M H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {g : BilinearField I M}

/-- The reciprocal length `b = |dv|⁻¹` of a differential. -/
def reciprocal (g : BilinearField I M) (v : M → ℝ) (p : M) : ℝ :=
  (√(g p (gradient I g v p) (gradient I g v p)))⁻¹

/-- Item (6). The coordinates `(v, y¹, y²)` are an orthonormal basis of the model space. -/
theorem chart_volume (hg : IsRiemannian I g) (X : MetricCoordinates I M)
    (e : OrthonormalBasis (Unit ⊕ Fin 2) ℝ E) {v : M → ℝ}
    (hd : ∀ y ∈ X.source, MDifferentiableAt I 𝓘(ℝ,ℝ) v (X.toFun y))
    (hv : EqOn (v ∘ X.toFun) (e.toBasis.coord (.inl ())) X.source) :
    let G := fun y => gram (X.form g y) e.toBasis
    let γ := fun y => (G y).toBlocks₂₂
    let b := fun y => reciprocal g v (X.toFun y)
    (∀ y ∈ X.source, (G y).PosDef ∧ (γ y).PosDef ∧ mvfderiv I v (X.toFun y)
        (X.paramD y (e (.inl ()))) = 1 ∧ 0 < b y ∧ g (X.toFun y) (gradient I g v (X.toFun y))
        (gradient I g v (X.toFun y)) = (b y ^ 2)⁻¹ ∧ √|(G y).det| = b y * √(γ y).det) ∧
    ∀ {f : M → ℝ≥0∞}, Measurable f → Function.support f ⊆ X.target →
      ∫⁻ p, f p ∂hg.toSmoothMetric.volumeMeasure e =
        ∫⁻ y in X.source, f (X.toFun y) * ENNReal.ofReal (b y * √(γ y).det) := by
  intro G γ b
  have hG (y : E) (hy : y ∈ X.source) : (G y).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply,star_trivial,G,gram_apply]
      exact hg.symm _ _ _
    · rw [star_trivial]
      change 0 < x ⬝ᵥ (LinearMap.BilinForm.toMatrix _ _ *ᵥ x)
      rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact hg.positive _ _ ((map_ne_zero_iff _ (X.paramD_injective hy)).mpr (by simpa using hx))
  have hγ (y : E) (hy : y ∈ X.source) : (γ y).PosDef := (hG y hy).submatrix Sum.inr_injective
  have h₁ (y : E) (hy : y ∈ X.source) :
      mvfderiv I v (X.toFun y) (X.paramD y (e (.inl ()))) = 1 := by
    have h := mfderiv_comp_mfderivWithin y (hd y hy)
      ((X.parametrization y hy).mdifferentiableWithinAt one_ne_zero)
      (X.source_unique y hy).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr hv (hv hy),
      show (e.toBasis.coord (.inl ()) : E → ℝ) =
        (e.toBasis.coord (.inl ())).toContinuousLinearMap from rfl,
      ContinuousLinearMap.fderivWithin _ (X.source_unique y hy)] at h
    refine (DFunLike.congr_fun h.symm (e (.inl ()))).trans ?_
    change e.toBasis.coord (.inl ()) (e (.inl ())) = 1
    rw [← OrthonormalBasis.coe_toBasis,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]
  have h₂ (y : E) (hy : y ∈ X.source) :
      0 < g (X.toFun y) (gradient I g v (X.toFun y)) (gradient I g v (X.toFun y)) := by
    refine hg.positive _ _ fun h => ?_
    have := h₁ y hy
    rw [← hg.toSmoothMetric.gradient_pairing,h,map_zero,_root_.zero_apply] at this
    exact zero_ne_one this
  have h₃ (y : E) (hy : y ∈ X.source) : √|(G y).det| = b y * √(γ y).det := by
    have h := (level_density_chart hg.toSmoothMetric X e.toBasis (fun _ => v) hy
      (fun _ => hd y hy) (fun _ => hv) ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hγ y hy).det_pos.ne'))).2
    rw [det_unique (n := Unit),of_apply,abs_of_pos (h₂ y hy)] at h
    change |(G y).det| = |(γ y).det| / _ at h
    rw [abs_of_pos (hγ y hy).det_pos] at h
    rw [h,Real.sqrt_div (hγ y hy).det_pos.le,div_eq_inv_mul]
    rfl
  refine ⟨fun y hy => ⟨hG y hy,hγ y hy,h₁ y hy,inv_pos.mpr (Real.sqrt_pos.mpr (h₂ y hy)),?_,
    h₃ y hy⟩,fun {f} hf hs => ?_⟩
  · rw [show b y = (√_)⁻¹ from rfl,inv_pow,inv_inv,Real.sq_sqrt (h₂ y hy).le]
  rw [hg.toSmoothMetric.lintegral_volumeMeasure e X hf hs]
  refine lintegral_congr_ae ((ae_restrict_iff' X.source_measurable).mpr (.of_forall fun y hy => ?_))
  exact congrArg (fun r => f (X.toFun y) * ENNReal.ofReal r) (h₃ y hy)

end Curvature.TransportCap.Background
