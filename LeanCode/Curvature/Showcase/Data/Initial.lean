import Curvature.Showcase.Data.Volume
import Curvature.Showcase.Data.Ends

/-!
# Initial data of the showcase as maximal data of the library

The conditions `InitialData.Good` hold for every datum of the showcase, the sizes `D.size m` are
the intrinsic sizes `P m` of the library, and the two notions of an asymptotically flat datum agree.
The comparison of the constraints and of the pointwise lengths of `∇ʲ Ric` and `∇ʲ k` enters the
theorems `good_from` and `size_from` as a hypothesis, in the form in which it is proved for every
three-manifold.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section

universe u

namespace Curvature.Showcase.InitialData

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable (D : InitialData.{u})

instance : BorelSpace D.S := ⟨rfl⟩

theorem smoothEntries : Atlas.SmoothEntries Initial.basis D.k :=
  (smoothEntries_iff D.k).mpr D.smooth

/-- The conditions of the library hold as soon as the constraints agree. -/
theorem good_from (hc : Initial.Constraints (isRiemannian D.g) D.k ↔
      (∀ x, trace D.g D.k x = 0) ∧ (∀ x, scalar D.g x = tensorSq D.g D.k x 0) ∧
        ∀ x, div D.g D.k x = 0) : D.Good where
  metric := isRiemannian D.g
  complete := (complete_iff D.g _).mp D.complete
  regular := D.smoothEntries
  constraints := hc.mpr ⟨D.maximal, D.hamiltonian, D.momentum⟩

variable {D} (h : D.Good)

/-- The sizes agree if the lengths of the covariant derivatives agree at every point. -/
theorem size_from
    (hR : ∀ x j, ricciSq D.g x j = h.metric.tensorNorm (h.metric.ricciJetTensor j x) ^ 2)
    (hT : ∀ (hk : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField D.k)) x j,
      tensorSq D.g D.k x j = h.metric.tensorNorm (h.metric.covJets hk j x) ^ 2) (m : ℕ) :
    D.size m = (D.toMaximal h).P m := by
  have hk : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField D.k) :=
    (D.toMaximal h).k_regular.coarea
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) ?_ ?_
  · exact L2_eq_tensorL2 D.g h.metric (h.metric.ricciJetTensor j) fun x => hR x j
  · exact L2_eq_tensorL2 D.g h.metric (h.metric.covJets hk (j + 1)) fun x => hT hk x (j + 1)

variable (D) in
theorem flat_iff : D.AsymptoticallyFlat ↔ (D.toMaximal h).AsymptoticallyFlat :=
  exists_isEnd_iff h.metric h.regular

end Curvature.Showcase.InitialData
