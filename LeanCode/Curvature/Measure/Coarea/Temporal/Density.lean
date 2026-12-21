import Curvature.Measure.Coarea.Temporal.Slice
import Curvature.Measure.Coarea.Temporal.Volume
import Curvature.Measure.Coarea.FoliationChart.Block
import Curvature.Geometry.Gram
import Curvature.Measure.ProductVolume

/-!
# The lapse factor in the determinant

The time component of the inverse metric in a C¹ temporal chart
is the squared length of the gradient. Block elimination on the
single time row relates the determinant to the spatial minor.

See `st:coarea:temporal-density`.
-/

open Filter MeasureTheory Set Module Manifold Matrix
open scoped ENNReal Manifold Topology ContDiff Matrix
noncomputable section

namespace Curvature.Coarea

open Chart

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def TemporalSlab.frame : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × V) := by
  have he : finrank ℝ (WithLp 2 (ℝ × V)) = finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × V)).finrank_eq,finrank_prod,
      finrank_self,h.spatial,h.dimension]
  exact (stdOrthonormalBasis ℝ E).repr.trans
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × V))).reindex (finCongr he)).repr.symm

namespace TemporalChart

variable (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × V))

def split : E ≃L[ℝ] ℝ × V :=
  e.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V)

theorem split_volume [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V] :
    MeasurePreserving (split e) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp _ _).comp e.measurePreserving

variable (b : OrthonormalBasis κ ℝ V)

def frame : OrthonormalBasis (Unit ⊕ κ) ℝ E :=
  ((OrthonormalBasis.singleton Unit ℝ).prod b).map e.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [DecidableEq κ] in
theorem frame_time : frame e b (.inl ()) = (split e).symm (1,0) := by
  rw [frame,OrthonormalBasis.map_apply,OrthonormalBasis.prod_apply]
  simp only [Sum.elim_inl,Function.comp_apply,OrthonormalBasis.singleton_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [DecidableEq κ] in
theorem frame_space (i : κ) : frame e b (.inr i) = (split e).symm (0,b i) := by
  rw [frame,OrthonormalBasis.map_apply,OrthonormalBasis.prod_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [DecidableEq κ] in
theorem frame_repr (v : E) : (frame e b).toBasis.repr v (.inl ()) = (split e v).1 := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,frame_time]
  change inner ℝ (e.symm (WithLp.toLp 2 (1,0))) v = _
  rw [← e.inner_map_map,e.apply_symm_apply,WithLp.prod_inner_apply]
  simp [split]

variable {e} (X : TemporalChart I t (split e)) {z : E}

def lower (g : BilinearField I M) (z : E) : Form V :=
  pullForm ((split e).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V)) (X.form g z)

theorem lower_apply (g : BilinearField I M) (z : E) (u v : V) :
    X.lower g z u v = X.form g z ((split e).symm (0,u)) ((split e).symm (0,v)) := rfl

variable [IsManifold I ∞ M]
include h

theorem lower_positive (hz : z ∈ X.source) (u : V) (hu : u ≠ 0) : 0 < X.lower g z u u := by
  apply h.spatial_positive (p := X.toFun z)
    (u := X.paramD z ((split e).symm (0,u)))
  · rw [X.dt hz h.clock,(split e).apply_symm_apply]
  · have hn : (0,u) ≠ (0 : ℝ × V) := fun h => hu (congrArg Prod.snd h)
    exact (map_ne_zero_iff _ (X.paramD_injective hz)).mpr
      ((map_ne_zero_iff _ (split e).symm.injective).mpr hn)

omit [FiniteDimensional ℝ V] in
theorem inverse_time (hz : z ∈ X.source) :
    (gram (X.form g z) (frame e b).toBasis)⁻¹ (.inl ()) (.inl ()) =
      clockSquare I g t (X.toFun z) := by
  let v := X.coordD (X.toFun z) (gradient I g t (X.toFun z))
  have hs : IsMetricOn (fun _ : E => X.form g z) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ _ _ => h.metric.symm _ _ _,
      fun _ _ => X.form_invertible h.metric.toSmoothMetric hz⟩
  have hp (u) : X.form g z v u = (split e u).1 := by
    rw [MetricCoordinates.form_apply,show v = _ from rfl, X.paramD_coordD hz,
      h.metric.toSmoothMetric.gradient_pairing,X.dt hz h.clock]
  have hw := hs.coord_inverse_gram (mem_univ z) (frame e b).toBasis v (.inl ())
  rw [frame_repr] at hw
  simp only [OrthonormalBasis.coe_toBasis,hp,Fintype.sum_sum_type,frame_space,show (default : Unit) = () from rfl,frame_time,
    (split e).apply_symm_apply,mul_zero,Finset.sum_const_zero,add_zero,Fintype.sum_unique,
    mul_one] at hw
  have hc := (X.dt hz h.clock v).symm
  unfold v at hc
  rw [X.paramD_coordD hz,← h.metric.toSmoothMetric.gradient_pairing] at hc
  exact hw.symm.trans hc

omit h [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem schur_time {G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ}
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

theorem lower_det_pos (hz : z ∈ X.source) : 0 < (gram (X.lower g z) b.toBasis).det :=
  gram_det_positive b.toBasis _ (fun _ _ => h.metric.symm _ _ _) (X.lower_positive h hz)

theorem determinant (hz : z ∈ X.source) :
    (gram (X.form g z) (frame e b).toBasis).det =
      -(gram (X.lower g z) b.toBasis).det * lapse I g t (X.toFun z) ^ 2 := by
  let G := gram (X.form g z) (frame e b).toBasis
  have he : G.toBlocks₂₂ = gram (X.lower g z) b.toBasis := by
    ext i k
    change G (.inr i) (.inr k) = _
    unfold G
    rw [Chart.gram_apply,Chart.gram_apply,OrthonormalBasis.coe_toBasis,
      frame_space,frame_space,lower_apply]
    rfl
  have hs (i j) : G i j = G j i := by
    unfold G
    rw [Chart.gram_apply,Chart.gram_apply]
    exact h.metric.symm _ _ _
  have hg : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (gram_det_ne_zero (X.form_invertible h.metric.toSmoothMetric hz) _))
  have hq : IsUnit G.toBlocks₂₂ := by
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (X.lower_det_pos h b hz).ne')
  rw [schur_time hs hg hq,he,X.inverse_time h b hz,lapse_sq (h.timelike _),inv_neg,neg_mul,
    mul_neg,neg_neg]

theorem density_eq (a : OrthonormalBasis ι ℝ E) (hz : z ∈ X.source) :
    X.density a g z = lapse I g t (X.toFun z) * metricDensity b (X.lower g z) := by
  rw [MetricCoordinates.density,metricDensity_basis a (frame e b),
    metricDensity,metricDensity, X.determinant h b hz,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg (lapse I g t (X.toFun z))),Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq (h.lapse_pos _).le,mul_comm]

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

theorem density_section (a : OrthonormalBasis ι ℝ E) (r : J) [Nonempty (P r)]
    {y : V} (hy : y ∈ X.sectionSource r) :
    X.density a g ((split e).symm (r.val,y)) =
      lapse I g t (X.toFun ((split e).symm (r.val,y))) *
        (X.sectionCoordinates h r).density b (inducedField 𝓘(ℝ,V) I (j r) g) y := by
  have he : (X.sectionCoordinates h r).form (inducedField 𝓘(ℝ,V) I (j r) g) y =
      X.lower g ((split e).symm (r.val,y)) := by
    ext u v
    exact X.section_form h r hy u v
  rw [X.density_eq h b a hy,MetricCoordinates.density,he]

end TemporalChart
end Curvature.Coarea
