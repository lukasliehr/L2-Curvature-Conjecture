import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.Einstein.EndClass
import Curvature.Introduction.End
import Curvature.Restart.NormalBounds.Dilation.First
import Curvature.Terminal.InitialCoordinates

/-!
# The exterior of the initial coordinate datum

Lemma `st:fd198-1:initial-end`. The global chart `x` of initial coordinate
data restricts to an end chart on the complement of `x⁻¹(B̄₁)`. Its arrays
are the restrictions of the global Cartesian arrays. A weak derivative on
the whole space restricts to the weak derivative on the open exterior, so
every weighted or unweighted norm there is at most the global one.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open ClassicalLapse (chartArray EndData)
open Extension.Classical (MatArray MemW Wnorm entries)
open Harmonic (X metricMatrix)
open Restart.NormalBounds.Dilation (entriesIso)
open Sobolev (axis classicalGradient)
open Weighted (JetIndex LocalSobolev MemSobolev MemWeighted Region derivative exterior
  unweightedNorm vol weightedNorm weightedPartial)

universe u

local notation "S₃" => 𝓘(ℝ,X)

namespace InitialEnd

section Restriction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω V : Region} {s : ℕ} {δ : ℝ} {f : X → E} (e : E ≃ₗᵢ[ℝ] F)

/-- Weak derivatives restrict to open subsets and commute with a change of the array type. -/
theorem partial_restrict (hf : LocalSobolev Ω s f) (hV : V ≤ Ω) (α : JetIndex s) :
    derivative V α.val (e ∘ f) =ᵐ[vol V] e ∘ derivative Ω α.val f := by
  have h := (hf.restrict hV).derivative_linear e.toContinuousLinearEquiv.toContinuousLinearMap α
  refine h.trans ?_
  filter_upwards [hf.derivative_restrict hV (Weighted.mem_indices.mp α.property)] with x hx
  exact congrArg e hx

theorem partial_norm_le (hf : LocalSobolev Ω s f) (hV : V ≤ Ω) (α : JetIndex s) :
    eLpNorm (derivative V α.val (e ∘ f)) 2 (vol V) ≤
      eLpNorm (derivative Ω α.val f) 2 (vol Ω) := by
  rw [eLpNorm_congr_ae (partial_restrict e hf hV α)]
  exact (eLpNorm_congr_norm_ae (.of_forall fun x => e.norm_map _)).trans_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hV))

theorem weighted_partial_le (hf : LocalSobolev Ω s f) (hV : V ≤ Ω) (α : JetIndex s) :
    eLpNorm (weightedPartial V δ α.val (e ∘ f)) 2 (vol V) ≤
      eLpNorm (weightedPartial Ω δ α.val f) 2 (vol Ω) := by
  refine (eLpNorm_congr_norm_ae ?_).trans_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hV))
  filter_upwards [partial_restrict e hf hV α] with x hx
  rw [weightedPartial,weightedPartial,hx,norm_smul,norm_smul]
  exact congrArg _ (e.norm_map _)

theorem weighted_restrict (hf : LocalSobolev Ω s f) (hV : V ≤ Ω) :
    weightedNorm V s δ (e ∘ f) ≤ weightedNorm Ω s δ f := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.weightedNorm_sq,Weighted.weightedNorm_sq]
  exact Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le (weighted_partial_le e hf hV α) 2

/-- Both conventions for `H^s(dx)`: the square sum and the sum of the partial norms. -/
theorem unweighted_restrict (hf : LocalSobolev Ω s f) (hV : V ≤ Ω) :
    unweightedNorm V s (e ∘ f) ≤ unweightedNorm Ω s f ∧
      Wnorm V s 2 (e ∘ f) ≤ Wnorm Ω s 2 f := by
  refine ⟨?_,Finset.sum_le_sum fun α _ => partial_norm_le e hf hV α⟩
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedNorm_sq]
  exact Finset.sum_le_sum fun α _ => pow_le_pow_left₀ zero_le (partial_norm_le e hf hV α) 2

omit [CompleteSpace E] in
theorem memW_two (hf : MemSobolev Ω s f) : MemW Ω s 2 f :=
  ⟨one_le_two,fun α => hf.1.weak α,
    ENNReal.sum_lt_top.mpr fun α _ => Weighted.unweightedNorm_finite_iff.mp hf.2 α⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The ordered gradient under an isometry of the array type. -/
theorem gradient_isometry (f : X → E) :
    classicalGradient (e ∘ f) =
      LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin 3 => e) ∘ classicalGradient f := by
  funext x
  refine PiLp.ext fun i => ?_
  change fderiv ℝ (e ∘ f) x (axis i) = e (fderiv ℝ f x (axis i))
  rw [e.comp_fderiv]
  rfl

end Restriction

end InitialEnd

namespace InitialCoordinates
open InitialEnd

variable {D : MaximalData.{u}} {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀)

/-- The complement of the compact core `x⁻¹(B̄₁)` with the restriction of the global chart. -/
def endChart : EndChart D.M where
  core := C.x ⁻¹' closedBall 0 1
  compact := by
    have h := (isCompact_closedBall (0:X) 1).image C.x.symm.continuous
    exact (C.x.toEquiv.image_symm_eq_preimage _).symm ▸ h
  chart := C.x.toHomeomorph.toOpenPartialHomeomorph.restrOpen (C.x ⁻¹' (exterior 1 : Set X))
    ((exterior 1).isOpen.preimage C.x.continuous)
  source := by
    ext p
    change (True ∧ 1 < ‖C.x p‖) ↔ ¬ C.x p ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff,not_le,true_and]
  target := by
    ext z
    change (True ∧ 1 < ‖C.x (C.x.symm z)‖) ↔ 1 < ‖z‖
    rw [C.x.apply_symm_apply,true_and]
  atlas := (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨C.x.contMDiff.contMDiffOn,C.x.symm.contMDiff.contMDiffOn⟩

theorem endChart_apply (p : D.M) : C.endChart.chart p = C.x p := rfl

theorem endChart_symm (z : X) : C.endChart.chart.symm z = C.x.symm z := rfl

/-- The coordinate matrices of the end chart are the global Cartesian arrays. -/
theorem endChart_matrix (B : BilinearField S₃ D.M) :
    metricMatrix C.endChart.chart B = components (inducedField S₃ S₃ C.x.symm B) := rfl

theorem endChart_array (B : BilinearField S₃ D.M) :
    C.endChart.array B = entriesIso.symm ∘ components (inducedField S₃ S₃ C.x.symm B) := by
  funext z
  refine PiLp.ext fun ij => ?_
  simp only [EndChart.array,WithLp.ofLp_toLp,Initial.basis,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  rfl

theorem chartArray_eq (B : BilinearField S₃ D.M) :
    chartArray C.endChart.chart B = C.endChart.array B := (C.endChart_array B).symm

theorem endChart_metricArray :
    C.endChart.metricArray D.g = entriesIso.symm ∘ fun y => components C.g y - 1 := by
  funext z
  refine PiLp.ext fun ij => ?_
  change C.endChart.array D.g z ij - _ = _
  rw [C.endChart_array]
  rfl

theorem endChart_comparison : Harmonic.Comparison D.g C.endChart.chart Λ₀ :=
  fun z _ v => C.bounds.comparable z v

/-- The unweighted norms of the first-order arrays on the exterior, in both conventions. -/
theorem endChart_norms (q : ℕ) :
    (MemSobolev (exterior 1) q (classicalGradient (C.endChart.array D.g)) ∧
      unweightedNorm (exterior 1) q (classicalGradient (C.endChart.array D.g)) ≤
        unweightedNorm ⊤ q (classicalGradient (components C.g)) ∧
      Wnorm (exterior 1) q 2 (classicalGradient (C.endChart.array D.g)) ≤
        Wnorm ⊤ q 2 (classicalGradient (components C.g))) ∧
    MemSobolev (exterior 1) q (C.endChart.array D.k) ∧
      unweightedNorm (exterior 1) q (C.endChart.array D.k) ≤
        unweightedNorm ⊤ q (components C.k) ∧
      Wnorm (exterior 1) q 2 (C.endChart.array D.k) ≤ Wnorm ⊤ q 2 (components C.k) := by
  have hg := C.bounds.gradient q
  have hk := C.bounds.second q
  rw [C.endChart_array,C.endChart_array,gradient_isometry]
  have h₁ := unweighted_restrict (LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Fin 3 => entriesIso.symm)) hg.1 (le_top (a := exterior 1))
  have h₂ := unweighted_restrict entriesIso.symm hk.1 (le_top (a := exterior 1))
  exact ⟨⟨⟨(hg.1.restrict le_top).linear (LinearIsometryEquiv.piLpCongrRight 2
      (fun _ : Fin 3 => entriesIso.symm)).toContinuousLinearEquiv.toContinuousLinearMap,
      h₁.1.trans_lt hg.2⟩,h₁⟩,
    ⟨(hk.1.restrict le_top).linear entriesIso.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      h₂.1.trans_lt hk.2⟩,h₂⟩

theorem endChart_decays : D.Decays C.endChart := by
  have hg := C.bounds.metric_weighted
  have hk := C.bounds.second_weighted
  refine ⟨?_,?_⟩
  · rw [C.endChart_metricArray]
    exact ⟨(hg.1.restrict le_top).linear
      entriesIso.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      (weighted_restrict entriesIso.symm hg.1 le_top).trans_lt hg.2⟩
  · rw [C.endChart_array]
    exact ⟨(hk.1.restrict le_top).linear
      entriesIso.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      (weighted_restrict entriesIso.symm hk.1 le_top).trans_lt hk.2⟩

/-- The same end with radius one and constant `Λ₀` as input of the restart estimates. -/
def endData : EndData D where
  R := 1
  Λ := Λ₀
  radius := le_rfl
  Φ := C.endChart.chart
  atlas := C.endChart.atlas
  compact := by
    rw [C.endChart.source,compl_compl]
    exact C.endChart.compact
  target := C.endChart.target
  comparison := ⟨subset_rfl,C.bounds.one_le,by
    rintro y ⟨p,-,rfl⟩ v
    exact C.bounds.comparable _ v⟩
  initial_g q := by
    rw [C.chartArray_eq]
    exact memW_two (C.endChart_norms q).1.1
  initial_k q := by
    rw [C.chartArray_eq]
    exact memW_two (C.endChart_norms q).2.1

/-- **Lemma** `st:fd198-1:initial-end`. The complement of `K = x⁻¹(B̄₁)` with the restriction of
`x` is an asymptotically flat end chart. Its comparison constant is `Λ₀`, the arrays are the
global Cartesian arrays and all norms on `E₁` are bounded by those on the full chart. -/
theorem initial_end : ∃ c : EndChart D.M,
    c.core = C.x.symm '' closedBall 0 1 ∧ (∀ p, c.chart p = C.x p) ∧
    (∀ z, c.chart.symm z = C.x.symm z) ∧ D.Decays c ∧ Harmonic.Comparison D.g c.chart Λ₀ ∧
    metricMatrix c.chart D.g = components C.g ∧ metricMatrix c.chart D.k = components C.k ∧
    weightedNorm (exterior 1) 2 (-1/2) (c.metricArray D.g) ≤
      weightedNorm ⊤ 2 (-1/2) (fun y => components C.g y - 1) ∧
    weightedNorm (exterior 1) 1 (-3/2) (c.array D.k) ≤
      weightedNorm ⊤ 1 (-3/2) (components C.k) ∧
    ∀ q : ℕ, (MemSobolev (exterior 1) q (classicalGradient (c.array D.g)) ∧
        unweightedNorm (exterior 1) q (classicalGradient (c.array D.g)) ≤
          unweightedNorm ⊤ q (classicalGradient (components C.g)) ∧
        Wnorm (exterior 1) q 2 (classicalGradient (c.array D.g)) ≤
          Wnorm ⊤ q 2 (classicalGradient (components C.g))) ∧
      MemSobolev (exterior 1) q (c.array D.k) ∧
        unweightedNorm (exterior 1) q (c.array D.k) ≤ unweightedNorm ⊤ q (components C.k) ∧
        Wnorm (exterior 1) q 2 (c.array D.k) ≤ Wnorm ⊤ q 2 (components C.k) := by
  refine ⟨C.endChart,(C.x.toEquiv.image_symm_eq_preimage _).symm,C.endChart_apply,
    C.endChart_symm,C.endChart_decays,C.endChart_comparison,rfl,rfl,?_,?_,C.endChart_norms⟩
  · rw [C.endChart_metricArray]
    exact weighted_restrict entriesIso.symm C.bounds.metric_weighted.1 le_top
  · rw [C.endChart_array]
    exact weighted_restrict entriesIso.symm C.bounds.second_weighted.1 le_top

include C in
theorem asymptoticallyFlat : D.AsymptoticallyFlat := ⟨C.endChart,C.endChart_decays⟩

end InitialCoordinates
end Curvature.Terminal
