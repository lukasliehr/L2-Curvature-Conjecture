import Curvature.Harmonic.MetricChange.Substitution.Holder

/-!
# The integrated error envelope and the weak arrays

For `st:fd019-3:metric-change`, use the weighted first derivative and
the second derivative exactly once. The terms involving the Jacobian
derivatives carry the original error size as a common factor.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {L K C : ℝ} {Y : X → X} {g H : X → Mat 3} {U V : Set X}

private theorem measurable_value {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (ho : IsOpen V) (hf : ContinuousOn f V) : AEStronglyMeasurable f (volume.restrict V) :=
  hf.aestronglyMeasurable ho.measurableSet

private theorem measurable_jet (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ H U) :
    AEStronglyMeasurable (D₁ H) (volume.restrict U) ∧
    AEStronglyMeasurable (D₂ H) (volume.restrict U) := by
  have h₁ : ContinuousOn (D₁ H) U := fun _ hx =>
    (continuousAt_D₁ (hf.contDiffAt (ho.mem_nhds hx))).continuousWithinAt
  have h₂ : ContinuousOn (D₂ H) U := fun _ hx =>
    (continuousAt_D₂ (hf.contDiffAt (ho.mem_nhds hx))).continuousWithinAt
  exact ⟨measurable_value ho h₁,measurable_value ho h₂⟩

theorem envelope_two (hK : 0 ≤ K) (h : Data U Y g K) (hU : U ⊆ ball 0 L)
    (hm : errorSize U (error g Y) Y < ⊤) :
    eLpNorm (envelope Y (error g Y) (errorSize U (error g Y) Y).toReal) 2 (volume.restrict U) ≤
      ENNReal.ofReal (1 + derivativeFactor L K) * errorSize U (error g Y) Y := by
  let μ := volume.restrict U
  let E := error g Y
  let W := fun x => (1 + ‖D₁ (jac Y) x‖) * ‖D₁ E x‖
  let P := fun x => ‖D₁ (jac Y) x‖ + ‖D₁ (jac Y) x‖^2 + ‖D₂ (jac Y) x‖
  let m := (errorSize U E Y).toReal
  obtain ⟨hJ,hJ'⟩ := measurable_jet h.openSet (smooth_jac h.openSet h.smooth)
  obtain ⟨hE,hE'⟩ := measurable_jet h.openSet (smooth_error h.openSet h.metric h.smooth)
  have hW : AEStronglyMeasurable W μ :=
    ((aestronglyMeasurable_const (b := (1:ℝ))).add hJ.norm).mul hE.norm
  have hP : AEStronglyMeasurable P μ := (hJ.norm.add (hJ.norm.pow 2)).add hJ'.norm
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have h₁ : eLpNorm (W + fun x => ‖D₂ E x‖) 2 μ ≤ errorSize U E Y := by
    refine (eLpNorm_add_le hW hE'.norm hp).trans ?_
    rw [eLpNorm_norm]
    exact add_le_add (le_add_left le_rfl) le_rfl
  have h₂ : eLpNorm (m • P) 2 μ ≤ ENNReal.ofReal (derivativeFactor L K) * errorSize U E Y := by
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (show 0 ≤ m from ENNReal.toReal_nonneg),
      show ENNReal.ofReal m = errorSize U E Y from ENNReal.ofReal_toReal hm.ne, mul_comm]
    exact mul_le_mul_left (coefficient_terms hK hU hJ hJ' h.first h.second) _
  rw [ENNReal.ofReal_add zero_le_one (derivativeFactor_nonneg L hK),
    ENNReal.ofReal_one, add_mul, one_mul]
  exact (eLpNorm_add_le (hW.add hE'.norm) (hP.const_smul m) hp).trans (add_le_add h₁ h₂)

/-- Finiteness of the target size on an open set certifies that these
same arrays are the weak derivatives through order two. -/
theorem target_ordered (ho : IsOpen V) (hH : ContDiffOn ℝ ∞ H V) (ht : targetSize V H < ⊤) :
    OrderedData ⟨V,ho⟩ 2 2 H (D₁ H) (D₂ H) := by
  obtain ⟨h₁,h₂⟩ := measurable_jet ho hH
  have hh : ContDiffOn ℝ ∞ H (⟨V,ho⟩ : TopologicalSpace.Opens X) := hH
  have hb := (ENNReal.add_lt_top.mp ht).2
  obtain ⟨h₀,h₂'⟩ := ENNReal.add_lt_top.mp hb
  obtain ⟨hv,h₁'⟩ := ENNReal.add_lt_top.mp h₀
  refine ⟨⟨measurable_value ho hH.continuousOn,hv⟩,⟨h₁,h₁'⟩,⟨h₂,h₂'⟩,
    fun _ => ⟨hH.continuousOn.locallyIntegrableOn ho.measurableSet,fun i =>
      Sobolev.hasWeakDeriv_of_contDiffOn (hh.of_le (by simp)) (Sobolev.axis i)⟩,?_⟩
  intro _ i j
  have hd := hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  refine (Sobolev.directional_weak hd (vs := [Sobolev.axis i,Sobolev.axis j]) le_rfl).congr
    EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact H_apply (hH.contDiffAt (ho.mem_nhds hx)) (Sobolev.axis i) (Sobolev.axis j)

end Curvature.Harmonic.MetricChange
