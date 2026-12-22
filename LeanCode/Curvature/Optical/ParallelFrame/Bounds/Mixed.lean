import Curvature.Optical.ParallelFrame.Bounds.Gradient

/-!
# The spatial derivative in the mixed norm

For `st:alignment:broad-frame:bounds` first estimate the time
supremum of the Cartesian derivative at a single label. The two
terms on the right use the already controlled covariant derivative
and connection array.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open RaySup (maximum maximum_ge maximum_measurable xt_eq)

namespace ParallelFrame

theorem mixed_two {V : Type*} [NormedAddCommGroup V] {s a b : ℝ} {F : ℝ × X → V}
    {f g : ℝ × X → ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ContinuousOn f (strip s)) (hg : ContinuousOn g (strip s))
    (h : ∀ z ∈ strip s, ‖F z‖ ≤ a * f z + b * g z) :
    xt s 2 ⊤ F ≤ ENNReal.ofReal a * xt s 2 ⊤ f + ENNReal.ofReal b * xt s 2 ⊤ g := by
  let A (x) := ENNReal.ofReal a * maximum s f x
  let B (x) := ENNReal.ofReal b * maximum s g x
  have ha' := maximum_measurable hs hf
  have hb' := maximum_measurable hs hg
  have hA : Measurable A := measurable_const.mul ha'
  have hB : Measurable B := measurable_const.mul hb'
  have hm (x : X) : eLpNorm (fun t => F (t,x)) ⊤ (time s) ≤ A x + B x := by
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (h (t,x) ⟨ht,mem_univ _⟩)).trans
      (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
    apply add_le_add
    · exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
        (by rw [← Real.norm_eq_abs,ofReal_norm]; exact maximum_ge ht x f)) _
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (by rw [← Real.norm_eq_abs,ofReal_norm]; exact maximum_ge ht x g)) _
  rw [xt_eq hs hf,xt_eq hs hg]
  refine le_trans (b := eLpNorm (A+B) 2 volume) (eLpNorm_mono_enorm ?_)
    ((eLpNorm_add_le hA.aestronglyMeasurable hB.aestronglyMeasurable
      (by norm_num)).trans (add_le_add ?_ ?_))
  · exact fun x => by rw [enorm_eq_self,enorm_eq_self]; exact hm x
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ ha'.aestronglyMeasurable
      (.of_forall fun x => by simp only [enorm_eq_self,A,le_refl])
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hb'.aestronglyMeasurable
      (.of_forall fun x => by simp only [enorm_eq_self,B,le_refl])

end ParallelFrame

namespace BroadFace

open ParallelFrame (Array₃ spatialCost covariantCost fieldCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M)

theorem frameSpatial_bound :
    xt s 2 ⊤ H.frameSpatial ≤ ENNReal.ofReal (spatialCost K₀ Λ * η) := by
  have hΛ := H.one_le
  have he := H.size.1
  have hc := ParallelFrame.covariantCost_pos H.one_le_K₀ hΛ
  have hf := ParallelFrame.fieldCost_pos H.one_le_K₀ hΛ
  have h := ParallelFrame.mixed_two (F := H.frameSpatial) (g := fun z => ‖H.connectionArray z‖)
    H.time.1 (by positivity : 0 ≤ 4*Λ) (by positivity : 0 ≤ 16*√Λ)
    H.frameDerivative_continuous H.connectionArray_continuous.norm
    (fun _ hz => H.frameSpatial_le hz)
  have heq : xt s 2 ⊤ (fun z => ‖H.connectionArray z‖) = xt s 2 ⊤ H.connectionArray := by
    simp only [xt,eLpNorm_norm]
  rw [heq] at h
  refine h.trans ((add_le_add (mul_le_mul_right (H.frame_max H.rotation_law (Or.inl rfl)) _)
    (mul_le_mul_right H.connectionArray_mixed _)).trans_eq ?_)
  rw [spatialCost,add_mul,mul_assoc (4*Λ),mul_assoc (16*√Λ),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Λ),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16*√Λ)]

end BroadFace
end Curvature.Optical
