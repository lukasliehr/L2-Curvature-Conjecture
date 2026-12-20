import Curvature.Weighted.WeakCalculus.Product
import Curvature.Weighted.Spaces

/-!
# Weighted membership at infinity

The last assertion of `st:fm005-1:weak-calculus`. A smaller transition
inside the zero collar transports global tests to the exterior. No
boundary trace or expansion at the inner sphere is assumed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology

noncomputable section

namespace Curvature.Weighted
open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω V W : Region} {s : ℕ} {f g : X → E} {η : X → ℝ} {a b R δ : ℝ}

/-- The inner open collar in an exterior domain. -/
def collar (R a : ℝ) : Region := exterior R ⊓ ball a

theorem exterior_anti (hle : a ≤ b) : exterior b ≤ exterior a :=
  fun _ hx => lt_of_le_of_lt hle hx

omit [NormedSpace ℝ E] in
theorem LocalL2.extend (hf : LocalL2 (exterior R) f) (ha : R < a)
    (hz : f =ᵐ[vol (collar R a)] 0) :
    LocalL2 ⊤ ((exterior R : Set X).indicator f) := by
  intro K _ hc
  let S := {x : X | a ≤ ‖x‖}
  have hS : IsClosed S := isClosed_le continuous_const continuous_norm
  have hm : MemLp (S.indicator f) 2 (volume.restrict K) := by
    rw [memLp_indicator_iff_restrict hS.measurableSet, Measure.restrict_restrict hS.measurableSet]
    exact hf _ (fun x hx => ha.trans_le hx.1) (hc.inter_left hS)
  refine hm.ae_eq (ae_restrict_of_ae ?_)
  filter_upwards [(ae_restrict_iff' (collar R a).isOpen.measurableSet).mp hz] with x hx
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs, indicator_of_mem (show x ∈ (exterior R : Set X) from ha.trans_le hs)]
  rw [indicator_of_notMem hs]
  by_cases h : x ∈ (exterior R : Set X)
  · rw [indicator_of_mem h]
    exact (hx ⟨h, show ‖x‖ < a from not_le.mp hs⟩).symm
  · rw [indicator_of_notMem h]

/-- Directional derivatives of tests on different open sets agree locally. -/
theorem testD_local {φ : 𝓓(Ω, ℝ)} {ψ : 𝓓(V, ℝ)} {x : X}
    (h : ⇑φ =ᶠ[𝓝 x] ⇑ψ) (vs : List X) : testD vs φ x = testD vs ψ x := by
  induction vs generalizing x with
  | nil => exact h.eq_of_nhds
  | cons v vs ih =>
    have he : ⇑(testD vs φ) =ᶠ[𝓝 x] ⇑(testD vs ψ) := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy
    rw [testD_cons, testD_cons, he.fderiv_eq]

private theorem pair_extension {φ : 𝓓((⊤ : Region), ℝ)} {ψ : 𝓓(exterior R, ℝ)}
    (hz : f =ᵐ[vol (collar R a)] 0) (he : ∀ x, a ≤ ‖x‖ → φ x = ψ x) :
    (∫ x, φ x • (exterior R : Set X).indicator f x) = ∫ x, ψ x • f x := by
  rw [← test_integral_eq ψ, ← integral_indicator (exterior R).isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (collar R a).isOpen.measurableSet).mp hz] with x hx
  by_cases h : x ∈ (exterior R : Set X)
  · rw [indicator_of_mem h, indicator_of_mem h]
    rcases lt_or_ge ‖x‖ a with hx' | hx'
    · simp [show f x = 0 from hx ⟨h, hx'⟩]
    · rw [he x hx']
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

private theorem cutoff_test (hR : 0 < R) (ha : R < a) (φ : 𝓓((⊤ : Region), ℝ)) :
    ∃ ψ : 𝓓(exterior R, ℝ), ∀ x, a ≤ ‖x‖ → ⇑φ =ᶠ[𝓝 x] ⇑ψ := by
  obtain ⟨c, hRc, hca⟩ := exists_between ha
  obtain ⟨d, hcd, hda⟩ := exists_between hca
  let ξ := outward c d 0
  have hξ : ExteriorCutoff c d ξ := exterior_cutoff (hR.trans hRc).le hcd
  have hs : tsupport ξ ⊆ (exterior R : Set X) := by
    refine Subset.trans (b := {x : X | c ≤ ‖x‖}) ?_ (fun _ hx => hRc.trans_le hx)
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    exact fun x hx => le_of_not_gt (fun hl => hx (hξ.2.2.1 x hl.le))
  refine ⟨⟨fun x => ξ x * φ x, hξ.1.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_left.trans hs⟩, fun x hx => ?_⟩
  filter_upwards [((exterior d).isOpen.mem_nhds (show x ∈ exterior d from hda.trans_le hx))]
    with y hy
  change φ y = ξ y * φ y
  rw [hξ.2.2.2 y hy, one_mul]

theorem weak_extend_zero {vs : List X} (hR : 0 < R) (ha : R < a)
    (hf : LocalL2 (exterior R) f) (hg : LocalL2 (exterior R) g)
    (h : HasWeakDeriv volume (exterior R) vs f g)
    (hf0 : f =ᵐ[vol (collar R a)] 0) (hg0 : g =ᵐ[vol (collar R a)] 0) :
    HasWeakDeriv volume ⊤ vs ((exterior R : Set X).indicator f)
      ((exterior R : Set X).indicator g) := by
  refine ⟨(hf.extend ha hf0).locallyIntegrable, (hg.extend ha hg0).locallyIntegrable,
    fun φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := cutoff_test hR ha φ
  rw [pair_extension (φ := φ) (ψ := ψ) hg0 (fun x hx => (hψ x hx).eq_of_nhds),
    pair_extension (φ := testD vs φ) (ψ := testD vs ψ) hf0
      (fun x hx => testD_local (hψ x hx) vs), h.equation]

variable [CompleteSpace E]

theorem LocalSobolev.extend_zero (hf : LocalSobolev (exterior R) s f) (hR : 0 < R)
    (ha : R < a) (hz : f =ᵐ[vol (collar R a)] 0) :
    LocalSobolev ⊤ s ((exterior R : Set X).indicator f) := by
  refine ⟨hf.localL2.extend ha hz, fun α => ?_⟩
  have hd := hf.derivative_local α
  have h0 := hf.vanish (V := collar R a) inf_le_left hz (mem_indices.mp α.property)
  exact ⟨_, hd.extend ha h0, weak_extend_zero hR ha hf.localL2 hd (hf.weak α) hz h0⟩

theorem LocalSobolev.weightedPartial_restrict (hf : LocalSobolev Ω s f)
    (hV : V ≤ Ω) (α : JetIndex s) :
    weightedPartial V δ α.val f =ᵐ[vol V] weightedPartial Ω δ α.val f := by
  filter_upwards [hf.derivative_restrict hV (mem_indices.mp α.property)] with x hx
  rw [weightedPartial, weightedPartial, hx]

theorem MemWeighted.restrict (hf : MemWeighted Ω s δ f) (hV : V ≤ Ω) :
    MemWeighted V s δ f := by
  refine ⟨hf.1.restrict hV, weightedNorm_finite_iff.mpr fun α => ?_⟩
  exact (((hf.partial_mem α).mono_measure (Measure.restrict_mono_set _ hV)).ae_eq
    (hf.1.weightedPartial_restrict hV α).symm).2

/-- Fill the compact part of a region using local square integrability. -/
theorem LocalSobolev.weighted_of_cover (hf : LocalSobolev Ω s f) (hV : V ≤ Ω)
    (hW : W ≤ Ω) (hw : MemWeighted W s δ f) {K : Set X} (hK : K ⊆ Ω)
    (hc : IsCompact K) (hcover : (V : Set X) ⊆ K ∪ (W : Set X)) :
    MemWeighted V s δ f := by
  refine ⟨hf.restrict hV, weightedNorm_finite_iff.mpr fun α => ?_⟩
  have hm : MemLp (weightedPartial Ω δ α.val f) 2 (vol W) :=
    (hw.partial_mem α).ae_eq (hf.weightedPartial_restrict hW α)
  have hk : MemLp (weightedPartial Ω δ α.val f) 2 (volume.restrict K) :=
    (hf.derivative_local α).smul_continuous (factor_smooth δ α.val).continuous.continuousOn
      K hK hc
  have hv : MemLp (weightedPartial Ω δ α.val f) 2 (vol V) := by
    refine (memLp_two_iff_integrable_sq_norm ((hf.weighted_measurable α).mono_measure
      (Measure.restrict_mono_set _ hV))).mpr ?_
    have hi : IntegrableOn (fun x => ‖weightedPartial Ω δ α.val f x‖ ^ 2) K volume :=
      (memLp_two_iff_integrable_sq_norm hk.1).mp hk
    exact (hi.union ((memLp_two_iff_integrable_sq_norm hm.1).mp hm)).mono_set hcover
  exact (hv.ae_eq (hf.weightedPartial_restrict hV α).symm).2

omit [CompleteSpace E] in
private theorem agrees_exterior (ha : R < a) (hb : a < b) (hη : ExteriorCutoff a b η)
    (f : X → E) :
    (exterior R : Set X).indicator (fun x => η x • f x) =ᵐ[vol (exterior b)] f := by
  filter_upwards [ae_restrict_mem (exterior b).isOpen.measurableSet] with x hx
  rw [indicator_of_mem (exterior_anti (ha.trans hb).le hx), hη.2.2.2 x hx, one_smul]

theorem MemNearInfinity.tail (hf : MemNearInfinity R s δ f) {c : ℝ} (hc : R < c) :
    MemWeighted (exterior c) s δ f := by
  obtain ⟨_, h, a, b, η, ha, hb, hη, hw⟩ := hf
  have ht := (hw.restrict (show exterior b ≤ ⊤ from le_top)).congr (agrees_exterior ha hb hη f)
  let K := Metric.closedBall (0 : X) b ∩ {x | c ≤ ‖x‖}
  refine h.weighted_of_cover (exterior_anti hc.le) (exterior_anti (ha.trans hb).le) ht
    (K := K) (fun _ hx => hc.trans_le hx.2)
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)) ?_
  intro x hx
  rcases le_or_gt ‖x‖ b with hxb | hxb
  · exact Or.inl ⟨by simpa [Metric.mem_closedBall] using hxb, show c ≤ ‖x‖ from le_of_lt hx⟩
  exact Or.inr hxb

theorem LocalSobolev.cutoff_of_tail (hf : LocalSobolev (exterior R) s f)
    (hR : 0 < R) (ha : R < a) (hb : a < b) (hη : ExteriorCutoff a b η)
    (ht : MemWeighted (exterior b) s δ f) :
    MemWeighted ⊤ s δ ((exterior R : Set X).indicator (fun x => η x • f x)) := by
  have hz : (fun x => η x • f x) =ᵐ[vol (collar R a)] 0 := by
    filter_upwards [ae_restrict_mem (collar R a).isOpen.measurableSet] with x hx
    rw [hη.2.2.1 x (le_of_lt hx.2), zero_smul, Pi.zero_apply]
  have h := (hf.mul_smooth hη.1.contDiffOn).extend_zero hR ha hz
  refine h.weighted_of_cover le_rfl le_top (ht.congr (agrees_exterior ha hb hη f).symm)
    (K := Metric.closedBall (0 : X) b) (subset_univ _) (isCompact_closedBall _ _) ?_
  intro x _
  rcases le_or_gt ‖x‖ b with hx | hx
  · exact Or.inl (by simpa [Metric.mem_closedBall] using hx)
  exact Or.inr hx

theorem MemNearInfinity.cutoff (hf : MemNearInfinity R s δ f) (ha : R < a) (hb : a < b)
    (hη : ExteriorCutoff a b η) :
    MemWeighted ⊤ s δ ((exterior R : Set X).indicator (fun x => η x • f x)) :=
  hf.2.1.cutoff_of_tail hf.1 ha hb hη (hf.tail (ha.trans hb))

theorem memNearInfinity_iff (hf : LocalSobolev (exterior R) s f) (hR : 0 < R) :
    MemNearInfinity R s δ f ↔ ∀ c, R < c → weightedNorm (exterior c) s δ f < ⊤ := by
  refine ⟨fun h _ hc => (h.tail hc).2, fun h => ?_⟩
  have ha : R < R + 1 := by linarith
  have hb : R + 1 < R + 2 := by linarith
  have hη := exterior_cutoff (hR.trans ha).le hb
  exact ⟨hR, hf, _, _, _, ha, hb, hη, hf.cutoff_of_tail hR ha hb hη
    ⟨hf.restrict (exterior_anti (ha.trans hb).le), h _ (ha.trans hb)⟩⟩

end Curvature.Weighted
