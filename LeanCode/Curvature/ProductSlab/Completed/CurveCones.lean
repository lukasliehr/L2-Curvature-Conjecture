import Curvature.ProductSlab.Completed.Curves
import Curvature.Wave.Normal.PullTest

/-!
# Local curves on relative cones

For `st:fd160-1:path-unique`. In the oriented time `q = ε(t-s)` a local curve restricts to a
continuous local `L²` slice field on every relative cone, which represents the pullback of the
distribution of the curve. A function which is continuous on a relative cone up to its caps also
gives such a field.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (ofFunction ofFunction_apply)
open Wave (cone mem_cone_iff)
open Wave.Normal

variable {a b s ε l R c Λ : ℝ} {x₀ : Space}

/-- The open interior of a cone in the oriented time lies in the open strip. -/
theorem cone_to_strip (h : TimeMap 0 l a b s ε) :
    ∀ q ∈ coneInterior l R c x₀, tau s ε q ∈ openStrip a b := by
  intro q hq
  refine ⟨?_,mem_univ _⟩
  have hq' : q.1 ∈ Ioo 0 l := hq.2.1
  have h₀ := h.maps 0 ⟨le_rfl,h.lt.le⟩
  have h₁ := h.maps l ⟨h.lt.le,le_rfl⟩
  change s + ε * q.1 ∈ Ioo a b
  rcases mul_self_eq_one_iff.mp h.sign with he | he <;> subst he
  · exact ⟨by linarith [h₀.1,hq'.1],by linarith [h₁.2,hq'.2]⟩
  · exact ⟨by linarith [h₁.1,hq'.2],by linarith [h₀.2,hq'.1]⟩

theorem coneSlice_bounded (q : ℝ) : Bornology.IsBounded (coneSlice l R c x₀ q) := by
  by_cases hq : q ∈ Icc 0 l
  · rw [coneSlice_eq hq]
    exact isBounded_ball
  · convert Bornology.isBounded_empty (α := Space)
    exact eq_empty_of_forall_notMem fun x hx => hq hx.1

theorem time_tendsto (h : TimeMap 0 l a b s ε) {a' b' : ℝ} (ha : 0 ≤ a') (hb : b' ≤ l) (q₀ : ℝ) :
    Tendsto (fun q => s + ε * q) (𝓝[Icc a' b'] q₀) (𝓝[Icc a b] (s + ε * q₀)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (Continuous.tendsto (by fun_prop) q₀).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact h.maps q ⟨ha.trans hq.1,hq.2.trans hb⟩

/-- The oriented change of time preserves Lebesgue measure. -/
theorem time_integral {G : ℝ → ℂ} (hε : ε * ε = 1) (hG : Integrable G) :
    Integrable (fun q => G (s + ε * q)) ∧ ∫ q, G (s + ε * q) = ∫ t, G t := by
  rcases mul_self_eq_one_iff.mp hε with he | he <;> subst he
  · simp only [one_mul]
    exact ⟨hG.comp_add_left s,integral_add_left_eq_self G s⟩
  · simp only [neg_one_mul,← sub_eq_add_neg]
    exact ⟨hG.comp_sub_left s,integral_sub_left_eq_self G volume s⟩

/-- A test on the cone pairs on a slice as on the whole space. -/
theorem pairing_eq (u : ConeField l R c x₀ ℂ) {q : ℝ} (hq : q ∈ Icc 0 l) {w : Space → ℂ}
    (hw : u.slice ⟨q,hq⟩ =ᵐ[volume.restrict (coneSlice l R c x₀ q)] w)
    (ψ : 𝓓(coneInterior l R c x₀, ℝ)) : u.pairing ψ q = ∫ x, ψ (q,x) • w x := by
  have h₁ : u.pairing ψ q = ∫ x in coneSlice l R c x₀ q, ψ (q,x) • w x := by
    refine integral_congr_ae ?_
    rw [u.rep_eq hq]
    filter_upwards [hw] with x hx
    exact congrArg (ψ (q,x) • ·) hx
  rw [h₁]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [test_off ψ fun h => hx h.1,zero_smul]

namespace LocalCurve

variable {u : ℝ → Space → ℂ} (hu : LocalCurve a b u) (h : TimeMap 0 l a b s ε)

/-- The restriction of a local curve to a relative cone in the time `q = ε(t-s)`. -/
def coneField (R c : ℝ) (x₀ : Space) : ConeField l R c x₀ ℂ :=
  ConeField.ofRep (fun q => u (s + ε * q))
    (fun q hq => (hu.memLp_bounded (h.maps q hq) (coneSlice_bounded q)).1)
    (fun q hq _ hK _ => hu.memLp_bounded (h.maps q hq) hK.isBounded)
    fun _ _ y r ha hb _ q₀ hq₀ =>
      (hu.tendsto_ball y r (h.maps q₀ ⟨ha.trans hq₀.1,hq₀.2.trans hb⟩)).comp
        (time_tendsto h ha hb q₀)

theorem coneField_slice (q : Icc 0 l) : (hu.coneField h R c x₀).slice q
    =ᵐ[volume.restrict (coneSlice l R c x₀ q)] u (s + ε * q) := AEEqFun.coeFn_mk _ _

/-- The field represents the pullback of the distribution of the curve. -/
theorem represents : (hu.coneField h R c x₀).Represents
    (pullDist h.sign (cone_to_strip h) (stripDist a b u)) := by
  intro ψ
  obtain ⟨hG,he⟩ := hu.apply (barTest h.sign (cone_to_strip h) ψ)
  set G : ℝ → ℂ := fun t => ∫ x, barTest h.sign (cone_to_strip h) ψ (t,x) • u t x
  obtain ⟨hH,hi⟩ := time_integral (s := s) h.sign hG
  have hp : ∀ q, G (s + ε * q) = ∫ x, ψ (q,x) • u (s + ε * q) x := fun q =>
    integral_congr_ae (.of_forall fun x =>
      congrArg (· • u (s + ε * q) x) (barTest_tau h.sign (cone_to_strip h) ψ (q,x)))
  have hq : ∀ q ∈ Ioo 0 l, G (s + ε * q) = (hu.coneField h R c x₀).pairing ψ q := fun q hq =>
    (hp q).trans (pairing_eq _ (Ioo_subset_Icc_self hq)
      (hu.coneField_slice h ⟨q,Ioo_subset_Icc_self hq⟩) ψ).symm
  refine ⟨hH.integrableOn.congr_fun hq measurableSet_Ioo,?_⟩
  rw [pullDist_apply,he,← setIntegral_congr_fun measurableSet_Ioo hq,← hi]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
  rw [hp q]
  have h₀ (x : Space) : ψ (q,x) = 0 := test_off ψ fun h => hq h.2.1
  simp only [h₀,zero_smul,integral_zero]

end LocalCurve

section Continuous

variable {g : ℝ × Space → ℂ} (hg : ContinuousOn g (cone l R c x₀))

/-- The slices of a function which is continuous on the relative cone. -/
def continuousField : ConeField l R c x₀ ℂ :=
  have hs : ∀ q, ContinuousOn (fun x => g (q,x)) (coneSlice l R c x₀ q) := fun q =>
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx => hx
  ConeField.ofRep (fun q x => g (q,x))
    (fun q _ => (hs q).aestronglyMeasurable (coneSlice_open q).measurableSet)
    (fun q _ K hK h => by
      obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ((hs q).mono h)
      haveI : IsFiniteMeasure ((volume : Measure Space).restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      refine MemLp.of_bound (((hs q).mono h).aestronglyMeasurable hK.measurableSet) C ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx)
    fun a' b' y r _ _ h q₀ hq₀ => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (slices_tendsto (isCompact_closedBall y r) (hg.mono fun p hp => h p.1 hp.1 hp.2) hq₀)
        (fun _ => zero_le) fun q => ?_
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ ball_subset_closedBall)

theorem continuousField_slice (q : Icc 0 l) : (continuousField hg).slice q
    =ᵐ[volume.restrict (coneSlice l R c x₀ q)] fun x => g (q,x) := AEEqFun.coeFn_mk _ _

/-- The field of a continuous function represents its distribution. -/
theorem continuousField_represents :
    (continuousField hg).Represents (ofFunction volume (coneInterior l R c x₀) g) := by
  intro ψ
  have hl : LocallyIntegrableOn g (coneInterior l R c x₀) volume :=
    (hg.mono fun p hp => hp.1).locallyIntegrableOn (coneInterior l R c x₀).isOpen.measurableSet
  have hi := Sobolev.integrable_test_smul hl ψ
  rw [Measure.volume_eq_prod] at hi
  have hq : ∀ q ∈ Ioo 0 l, ∫ x, ψ (q,x) • g (q,x) = (continuousField hg).pairing ψ q :=
    fun q hq => (pairing_eq _ (Ioo_subset_Icc_self hq)
      (continuousField_slice hg ⟨q,Ioo_subset_Icc_self hq⟩) ψ).symm
  refine ⟨hi.integral_prod_left.integrableOn.congr_fun hq measurableSet_Ioo,?_⟩
  rw [ofFunction_apply hl,Measure.volume_eq_prod,integral_prod _ hi,
    ← setIntegral_congr_fun measurableSet_Ioo hq]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
  have h₀ (x : Space) : ψ (q,x) = 0 := test_off ψ fun h => hq h.2.1
  simp only [h₀,zero_smul,integral_zero]

end Continuous

end Curvature.ProductSlab
