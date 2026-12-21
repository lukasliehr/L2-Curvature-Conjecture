import Curvature.ScalarRegion.ClosedCuts.Fields

/-!
# Compact scalar graph norm

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). Each term is an
extended L² norm for the induced volume. Finiteness precedes
conversion to the real numbers in the signed flux bound.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

namespace CutData

variable (R : CutData)

theorem core_finite : R.graphVolume R.core < ⊤ := by
  have hk : IsCompact R.core := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (R.graphDensity_continuous.mono R.core_subset)
  rw [graphVolume,withDensity_apply _ hk.measurableSet,
    Measure.restrict_restrict_of_subset R.core_subset]
  refine lt_of_le_of_lt (setLIntegral_mono' hk.measurableSet
    (g := fun _ => ENNReal.ofReal B) ?_) ?_
  · exact fun _ hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB _ hx))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

theorem core_integrable {f : ChartSpace → ℝ} (hc : ContinuousOn f R.B) :
    IntegrableOn f R.core R.graphVolume :=
  integrable_compact_of_measure (isCompact_closedBall _ _) R.core_finite (hc.mono R.core_subset)

def size (f : ChartSpace → ℝ) :=
  eLpNorm (fun x => Real.sqrt (f x)) 2 (R.graphVolume.restrict R.core)

theorem size_formula {f : ChartSpace → ℝ} (hc : ContinuousOn f R.B) (hn : ∀ x ∈ R.B, 0 ≤ f x) :
    R.size f < ⊤ ∧ (R.size f).toReal ^ 2 = ∫ x in R.core, f x ∂R.graphVolume := by
  have hh := (hc.mono R.core_subset).sqrt
  have he : (fun x => ‖Real.sqrt (f x)‖ ^ 2) =ᵐ[R.graphVolume.restrict R.core] f :=
    (ae_restrict_mem measurableSet_closedBall).mono fun x hx => by
      dsimp only
      rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hn _ (R.core_subset hx))]
  have hf : MemLp (fun x => Real.sqrt (f x)) 2 (R.graphVolume.restrict R.core) :=
    (memLp_two_iff_integrable_sq_norm (hh.aestronglyMeasurable measurableSet_closedBall)).mpr
      ((R.core_integrable hc).congr he.symm)
  refine ⟨hf.eLpNorm_lt_top,?_⟩
  rw [size,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness),ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity),← one_div,← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),integral_congr_ae he]

end CutData

namespace Field

variable {R : CutData} {K : Type*} [Fintype K] (Z : Field R K)

def values (x : ChartSpace) := Z.valueSq (R.graph x)
def tangential (x : ChartSpace) := Z.spatialSq (R.graph x) (R.T₀ x)
def transverse (x : ChartSpace) := Z.normalSq (R.graph x) (R.T₀ x)

def I := R.size Z.values + R.size Z.tangential + R.size Z.transverse

theorem continuous_values : ContinuousOn Z.values R.B := by
  have hc (i) := Germ.continuous R.union_subset (Z.smooth i)
  exact continuousOn_finsetSum _ fun i _ =>
    ((hc i).comp R.continuous_graph (fun x hx => Or.inr ⟨x,hx,rfl⟩)).pow 2

omit [Fintype K] in
theorem continuous_d (i : K) :
    ContinuousOn (fun x => Z.d i (R.graph x)) R.B :=
  (Germ.continuous R.union_subset (fun _ hp => Z.derivative i hp)).comp
    R.continuous_graph (fun x hx => Or.inr ⟨x,hx,rfl⟩)

theorem continuous_transverse : ContinuousOn Z.transverse R.B :=
  continuousOn_finsetSum _ fun i _ => ((Z.continuous_d i).clm_apply R.continuous_normal).pow 2

theorem continuous_tangential : ContinuousOn Z.tangential R.B := by
  have hv := R.smooth_inverse.smoothOn.continuousOn.comp R.continuous_graph R.graph_sub
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hd := Z.continuous_d i
  exact (hd.clm_apply (hv.clm_apply hd)).add ((hd.clm_apply R.continuous_normal).pow 2)

theorem finite_input : Z.I < ⊤ ∧
    (∫ x in R.core, Z.graphSq x ∂R.graphVolume) ≤ Z.I.toReal ^ 2 := by
  obtain ⟨hv,ev⟩ := R.size_formula Z.continuous_values (fun _ _ => Z.value_nonneg _)
  obtain ⟨ht,et⟩ := R.size_formula Z.continuous_tangential (fun x hx =>
    Z.spatial_nonneg (R.graph_sub hx) (R.graph_unit x hx))
  obtain ⟨hn,en⟩ := R.size_formula Z.continuous_transverse (fun _ _ => Z.normal_nonneg _ _)
  refine ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hv,ht⟩,hn⟩,?_⟩
  have iv := R.core_integrable Z.continuous_values
  have it := R.core_integrable Z.continuous_tangential
  have in' := R.core_integrable Z.continuous_transverse
  change (∫ x in R.core, (Z.values x + Z.tangential x) + Z.transverse x ∂R.graphVolume) ≤ _
  rw [integral_add (iv.fun_add it) in',integral_add iv it,← ev,← et,← en,
    I,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hv.ne,ht.ne⟩) hn.ne,
    ENNReal.toReal_add hv.ne ht.ne,add_sq,add_sq]
  have h₁ := ENNReal.toReal_nonneg (a := R.size Z.values)
  have h₂ := ENNReal.toReal_nonneg (a := R.size Z.tangential)
  have h₃ := ENNReal.toReal_nonneg (a := R.size Z.transverse)
  nlinarith only [mul_nonneg h₁ h₂,mul_nonneg (add_nonneg h₁ h₂) h₃]

theorem initial_bound (k : Kind) : R.graphFlux (Z.P k) ≤ R.tilt * Z.I.toReal ^ 2 := by
  have hc : ContinuousOn Z.graphSq R.B :=
    (Z.continuous_values.add Z.continuous_tangential).add Z.continuous_transverse
  refine le_trans ?_ (mul_le_mul_of_nonneg_left Z.finite_input.2 (tilt_pos R).le)
  rw [← integral_const_mul]
  exact setIntegral_mono_on (R.core_integrable (Z.good k).continuous_initial)
    ((R.core_integrable hc).const_mul _) measurableSet_closedBall
      (fun _ hx => Z.graph_bound k (R.core_subset hx))

end Field
end Curvature.ScalarRegion
