import Curvature.Bel.Cuts.FaceDensity.Compare
import Curvature.Bel.Realization.Null
import Curvature.Bel.Realization.Density
import Curvature.Bel.Phase.Disintegrate

/-!
# The optical trace of an arbitrary open realization

Lemma 19.44 (`st:fd021-1:other-traces`). The defining scalar is
compared with the phase extension only below the terminal time. Its
terminal slice is null for both measures by the regular-level tests,
without any transversality hypothesis on the comparison data.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) (o : c.Opt)

/-- Transfer the optical measure using the common defining function on
the open portion and the two independent null-cap statements. -/
theorem light_measure :
    (o.val.1.measure o.val.2).restrict (A.data.face (c.light o)) =
      ((A.data.σ (c.light o)).restrict (A.data.face (c.light o))).withDensity
        (fun p => ENNReal.ofReal (R.density p / o.val.1.b p)) := by
  let i := c.light o
  let K := A.data.face i
  let W := (A.data.U ∩ o.val.1.domain) ∩ {p : ChartPoint | p.1 < R.final}
  have hw : IsOpen W := (A.data.openU.inter o.val.1.domain_open).inter
    (isOpen_lt continuous_fst continuous_const)
  have ho : W ⊆ R.O := fun _ h => ⟨h.1.2.1, fun _ => h.2.le⟩
  have he : (A.data.σ i).restrict W = ((o.val.1.ambient o.val.2).σ).restrict W := by
    refine (A.data.level i).sigma_eq_on_open (o.val.1.ambient o.val.2) rfl W hw
      (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) ?_
    intro p hp
    change A.data.f i p = o.val.1.extension p - o.val.2
    rw [A.agrees i ⟨hp.1.1,ho hp⟩,o.val.1.extension_eq (ho hp)]
    rfl
  have ht (μ : Measure ChartPoint) (hn : μ (K ∩ R.leaf R.final) = 0) :
      μ.restrict K = μ.restrict (K ∩ W) := by
    apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with p hp
    apply propext
    refine ⟨fun h => ⟨h,⟨h.2.1,o.val.1.subset (A.face_O h)⟩,?_⟩, fun h => h.1⟩
    exact lt_of_le_of_ne ((A.face_subset h).2.1.trans c.le_final)
      (fun hfinal => hp ⟨h,A.face_O h,hfinal⟩)
  have hm : MeasurableSet (K ∩ W) := (A.data.compact_face i).measurableSet.inter hw.measurableSet
  have hσ : (A.data.σ i).restrict (K ∩ W) =
      (o.val.1.ambient o.val.2).σ.restrict (K ∩ W) := by
    rw [← Measure.restrict_restrict_of_subset (μ := A.data.σ i) (show K ∩ W ⊆ W from inter_subset_right),
      he, Measure.restrict_restrict_of_subset inter_subset_right]
  rw [ht _ (A.light_cap_null o),
    ht _ (measure_mono_null inter_subset_right (o.val.1.null_time o.val.2 R.final)),
    Phase.measure, restrict_withDensity hm,
    Measure.restrict_restrict_of_subset (inter_subset_right.trans ho), hσ]

theorem light_trace :
    (∫ p in A.data.face (c.light o), -A.data.action (c.light o) A.V p ∂A.data.σ (c.light o)) =
      ∫ p in c.D ∩ o.val.1.level o.val.2, P p (o.val.1.L p) ∂o.val.1.measure o.val.2 := by
  let i := c.light o
  have hm := (A.data.compact_face i).measurableSet
  have hw := ((o.val.1.weight_continuous.mono (show A.data.face i ⊆ R.O from
    fun _ hp => A.face_O hp)).aemeasurable (μ := A.data.σ i) hm).ennreal_ofReal
  rw [← A.face_light o, A.light_measure o, integral_withDensity_eq_integral_toReal_smul₀ hw
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hm
  intro p hp
  have ho := A.face_O hp
  dsimp only
  rw [A.action_light o hp, neg_neg, ENNReal.toReal_ofReal
    (div_nonneg (R.density_pos ho).le (o.val.1.positive p ho).le), smul_eq_mul, div_eq_mul_inv]

end Curvature.Bel.OpenData
