import Curvature.Optical.Massive.Commutator.Weak
import Curvature.Optical.Massive.Commutator.Smooth

/-!
# Compatibility of open-slab tests with the smooth formulas

The product derivative used on tests agrees with the project's
weak derivative convention. The gradient row is the usual smooth
row whenever the component field is smooth up to the caps.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Distributions
noncomputable section

namespace Curvature.Optical.Massive.Commutator.Weak

open Sharp (X openSlab)
open CutTrace (Base Pair entry)
open SectionCurl.Commutator (strip D Z D_smooth)

variable {s : ℝ} {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "U" => ClosedData.cylinder 0 s X

theorem derivative_iff (v : Base) {F G : Base → W}
    (hF : LocallyIntegrableOn F (openSlab s) volume)
    (hG : LocallyIntegrableOn G (openSlab s) volume) :
    derivative v (ordinary hF) = ordinary hG ↔
      Sobolev.HasWeakDeriv volume (openSlab s) [v] F G := by
  constructor
  · intro h
    refine ⟨hF,hG,fun φ => ?_⟩
    rw [List.length_singleton,pow_one,neg_one_smul]
    exact (DFunLike.congr_fun h φ).symm
  intro h
  apply LinearMap.ext
  intro φ
  have he := h.equation φ
  rw [List.length_singleton,pow_one,neg_one_smul] at he
  exact he.symm

def realize {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) : Action s W :=
  ordinary ((hF.mono subset).continuousOn.locallyIntegrableOn (openSlab s).isOpen.measurableSet)

theorem realize_add {F G : Base → W} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    realize hF + realize hG = realize (hF.add hG) := by
  apply LinearMap.ext
  intro φ
  have hi {u : Base → W} (h : ContDiffOn ℝ ∞ u U) :=
    Sobolev.integrable_test_smul (μ := volume)
      ((h.mono subset).continuousOn.locallyIntegrableOn (openSlab s).isOpen.measurableSet) φ
  change (∫ x, φ x • F x) + (∫ x, φ x • G x) = ∫ x, φ x • (F x + G x)
  simp_rw [smul_add]
  exact (integral_add (hi hF) (hi hG)).symm

theorem realize_scalar {m : Base → ℝ} (hm : ContDiffOn ℝ ∞ m U)
    {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) :
    scalar hm (realize hF) = realize (hm.smul hF) := by
  apply LinearMap.ext
  intro φ
  change (∫ x, mulTest hm φ x • F x) = ∫ x, φ x • m x • F x
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ openSlab s
  · rw [mulTest_apply hm φ hx,mul_comm,mul_smul]
  rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun h =>
    hx (φ.tsupport_subset h)),image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (mulTest hm φ) from fun h => hx ((mulTest hm φ).tsupport_subset h)),
    zero_smul,zero_smul]

theorem realize_post [CompleteSpace W] [CompleteSpace V] (L : W →L[ℝ] V)
    {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) :
    post L (realize hF) = realize (L.contDiff.comp_contDiffOn hF) := by
  apply LinearMap.ext
  intro φ
  have hi := Sobolev.integrable_test_smul (μ := volume)
    ((hF.mono subset).continuousOn.locallyIntegrableOn (openSlab s).isOpen.measurableSet) φ
  change L (∫ x, φ x • F x) = ∫ x, φ x • L (F x)
  rw [← L.integral_comp_comm hi]
  exact integral_congr_ae (.of_forall fun x => map_smul L (φ x) (F x))

theorem realize_derivative (hs : 0 < s) (v : Base)
    {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) :
    derivative v (realize hF) =
      realize (D_smooth (J := Time.Domain.closedInterval hs) v hF) := by
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply (derivative_iff v _ _).mpr
  have hc : ContDiffOn ℝ 1 F (openSlab s) := (hF.mono subset).of_le (by simp)
  refine (Sobolev.hasWeakDeriv_of_contDiffOn hc v).congr .rfl ?_
  filter_upwards [ae_restrict_mem (openSlab s).isOpen.measurableSet] with x hx
  exact congrArg (fun L : Base →L[ℝ] W => L v)
    (fderivWithin_of_mem_nhds (f := F) (mem_of_superset ((openSlab s).isOpen.mem_nhds hx) subset)).symm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (H : Hodge.Setting s E M)

theorem realize_row [CompleteSpace W] (S : W →L[ℝ] W) (i : Pair)
    {F : Base → W} (hF : ContDiffOn ℝ ∞ F U) :
    row H S i (realize hF) = realize (row_smooth H S hF i) := by
  rw [row,Fin.sum_univ_two,realize_derivative H.d.lt,realize_derivative H.d.lt,
    realize_post,realize_scalar,realize_scalar,realize_scalar,realize_add,realize_add]
  unfold Commutator.row
  simp only [Fin.sum_univ_two]
  rfl

end Curvature.Optical.Massive.Commutator.Weak
