import Curvature.Introduction.Assembly.Exact.Scalars
import Curvature.Introduction.Assembly.Exact.Tail

/-!
# Exact initial sizes and a sufficient decay condition

Lemma 1.18 (`st:ff001-1:exact`). A datum with finite order-zero size and
positive volume radius has exact real sizes. The decay test at one order
gives these hypotheses, the size at that order and asymptotic flatness.
At every order the constants, and even the chart, may depend on the order.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.MaximalData

universe u

variable (D : MaximalData.{u})

/-- The sufficient condition at one prescribed order. -/
theorem decay_sufficient {m : ℕ} (T : DecayTest D m) :
    D.P 0 < ⊤ ∧ 0 < volumeRadius D.metric 1 ∧ D.P m < ⊤ ∧ D.AsymptoticallyFlat :=
  ⟨(D.P_mono m.zero_le).trans_lt T.size_finite,T.volume_positive,T.size_finite,
    T.asymptoticallyFlat⟩

/-- The test at every order, with constants depending on the order. -/
theorem decay_all_orders (h : ∀ m, Nonempty (DecayTest D m)) :
    (∀ m, D.P m < ⊤) ∧ 0 < volumeRadius D.metric 1 ∧ D.AsymptoticallyFlat :=
  ⟨fun m => (h m).some.size_finite,(h 0).some.volume_positive,(h 0).some.asymptoticallyFlat⟩

/-- Both assertions of the lemma for one datum and one order. -/
theorem exact_initial_sizes (m : ℕ) :
    (D.P 0 < ⊤ → 0 < volumeRadius D.metric 1 →
      0 ≤ (D.P 0).toReal ∧ 0 < (volumeRadius D.metric 1).toReal ∧
        ENNReal.ofReal (D.P 0).toReal = D.P 0 ∧
        ENNReal.ofReal (volumeRadius D.metric 1).toReal = volumeRadius D.metric 1) ∧
    (Nonempty (DecayTest D m) →
      D.P 0 < ⊤ ∧ 0 < volumeRadius D.metric 1 ∧ D.P m < ⊤ ∧ D.AsymptoticallyFlat) :=
  ⟨D.exact_sizes,fun ⟨T⟩ => D.decay_sufficient T⟩

end Curvature.MaximalData
