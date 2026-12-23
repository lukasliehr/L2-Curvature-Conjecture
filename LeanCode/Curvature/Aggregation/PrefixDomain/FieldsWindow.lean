import Curvature.Aggregation.PrefixAngular.Main
import Curvature.Aggregation.PrefixData.Angular.Split
import Curvature.Aggregation.PrefixDomain.Choices

/-!
# The window of the labels and the split at two centres

Lemma `st:fd147-3:domain`, the interval of physical labels, the section areas and the sixth norms of
the differences of `Y°`. The common buffer of the datum bounds `|u₋|` and the areas of all sections
over the support of `χ₀`. Every signed prefix has the values of `u₋` on the closed slab, so its
symbols vanish off one interval, and the bounds are independent of the data.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixDomain

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.NormalData (Event Sign minus)
open PrefixAngular (common_buffer one_le_window window windowArea)
open PrefixData (FullChoices shear_time slots slots_length slots_sub)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **The window of the signed preparation domain.** The bound `w` of the labels and the bound `a`
of the section areas over the support of `χ₀` follow the parameters of `D₀`. For all sufficiently
small data the symbols of every signed prefix vanish off the labels `[-w,w]`. -/
theorem exists_window (G : FullChoices.{u} p) : ∃ w a : ℝ, 0 < w ∧ 1 ≤ a ∧
    ∀ N : DomainNumbers G, G.toDomainChoices.Small.{u} fun X D => ∀ (σ : Sign)
      (Z : SignedPrefix N.optical.toPrefixChoices X.S X.record.q.η),
      X.IsSigned D.labels.toLabelCharts G.comparisons.spec.1.2.2.2.2.1 G.cap.system σ Z →
        Z.LabelInterval (-w) w ∧ ∀ t ∈ Icc 0 X.S, ∀ (θ : Sphere) (v : ℝ),
          Z.area t v θ (tsupport G.χ₀) ≤ ENNReal.ofReal a := by
  obtain ⟨εA,CA,hA⟩ :=
    Strategy.Provisional.exists_angularWitness G.toDomainChoices.low.choices.toPreparation
  obtain ⟨-,η₀,h₀,H⟩ := common_buffer.{u} G.toDomainChoices hA
  have hw : 0 < window G.toDomainChoices := zero_lt_one.trans_le (one_le_window _)
  refine ⟨window G.toDomainChoices,max 1 (windowArea G.toDomainChoices),hw,le_max_left _ _,
    fun N => ⟨η₀,h₀,fun X D hX σ Z hZ => ?_⟩⟩
  obtain ⟨-,-,W⟩ := H X D hX
  refine ⟨⟨by linarith,fun r q hq θ hθ => ?_⟩,fun t ht θ v => ?_⟩
  · have h₁ : Z.phase.phase θ q = X.T.u minus (q.1,q.2,θ) :=
      (hZ.same.phase q.1 hq q.2 θ).trans (X.frame_fields hq θ).1.1
    rw [h₁] at hθ
    have h₂ := (W.vanish r 0 θ _ hθ q hq rfl).1
    rw [Real.rpow_zero,one_mul] at h₂
    exact ((hZ.symbols hq θ).2.2 r).trans h₂
  · rw [hZ.area_eq ht v θ]
    exact (W.area t ht θ v).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- The sixth norm of the difference of the spatial slots of `Y°` at the two centres of an ordered
pair, for every constant `K₁` above the shear constant of the tests. -/
theorem centres_le {C : OpticalChoices p} {S η h : ℝ} {Z : SignedPrefix C.toPrefixChoices S η}
    {E : SectorDatum C Z h} {T : AngularTests} (H : E.Estimates T) {K₁ : ℝ} (hT : T.shear ≤ K₁)
    (o : PairChoice Z) : eLpNorm (fun q => TransportCap.tensorLength Z.datum.slab q
      (slots (E.rest q (o.ν 0)) - slots (E.rest q (o.ν 1)),0)) 6 Z.dV ≤
        ENNReal.ofReal (K₁ * η * ‖(o.ν 0 : Space) - o.ν 1‖) := by
  have h₁ : ∀ q : Event, q.1 ∈ Icc 0 S → TransportCap.tensorLength Z.datum.slab q
      (slots (E.rest q (o.ν 0)) - slots (E.rest q (o.ν 1)),0) =
        Optical.PhaseSlab.size Z.datum.slab q (E.rest q (o.ν 0) - E.rest q (o.ν 1)) := by
    intro q hq
    rw [← slots_sub]
    refine slots_length (D := Z.datum.slab) hq fun m i hi => ?_
    have h₂ : m i = E.input.buffer.slab.T q := hi.trans (E.slab.T hq).symm
    have h₃ (θ : Sphere) : E.rest q θ m = 0 := (shear_time H.shear hq θ m i h₂).2
    rw [_root_.sub_apply,h₃,h₃,sub_zero]
  refine (eLpNorm_congr_ae ((Optical.PhaseSlab.slabVolume_carrier Z.datum.slab).mono h₁)).trans_le
    (((H.split_bounds (o.ν 0)).2.2.2.2 6 (.inr rfl) (o.ν 1)).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT Z.size.1.le) (norm_nonneg _)

end Curvature.Aggregation.PrefixDomain
