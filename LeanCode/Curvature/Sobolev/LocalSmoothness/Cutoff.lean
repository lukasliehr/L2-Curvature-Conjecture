import Curvature.Measure.Mollifier.Product
import Curvature.Weighted.WeakCalculus.Partial
import Curvature.Analysis.MixedProduct.Indices
import Curvature.Sobolev.IntegerOrder

/-!
# Localizing derivatives of every integer order

Corollary 4.38 (`st:fourier:local-smoothness`), Steps 1–2. We apply the
first-order product rule inductively to ordered words. Compact support of
the smooth factor puts the product of that factor with every ambient
test in the given open set. Its derivative remains supported there.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (Domain d)} {f g : Domain d → E} {η : Domain d → ℝ}

/-- The representatives need only be square integrable on compact subsets. -/
def LocalSquare (Ω : Opens (Domain d)) (f : Domain d → E) : Prop :=
  ∀ K ⊆ (Ω : Set (Domain d)), IsCompact K → MemLp f 2 (volume.restrict K)

variable [NormedSpace ℝ E]

/-- Every weak partial, including the empty derivative, has a local L² class. -/
def AllLocalPartials (Ω : Opens (Domain d)) (f : Domain d → E) : Prop :=
  ∀ α : MultiIndex d, ∃ g, LocalSquare Ω g ∧ HasWeakPartial Ω α f g

theorem AllLocalPartials.word (hf : AllLocalPartials Ω f) (w : List (Fin d)) :
    ∃ g, LocalSquare Ω g ∧ HasWeakDeriv volume Ω (w.map axis) f g := by
  obtain ⟨g, hg, hd⟩ := hf (multiplicity w)
  exact ⟨g, hg, HasWeakDeriv.perm hd (coordinateDirections_perm w).symm⟩

theorem AllLocalPartials.step (hf : AllLocalPartials Ω f) (i : Fin d) :
    ∃ g, LocalSquare Ω g ∧ AllLocalPartials Ω g ∧ HasWeakDeriv volume Ω [axis i] f g := by
  obtain ⟨g, hg, hd⟩ := hf.word [i]
  refine ⟨g, hg, fun α => ?_, hd⟩
  obtain ⟨u, hu, he⟩ := hf.word (i :: Mixed.word α)
  refine ⟨u, hu, hd.of_append ?_⟩
  simpa only [List.map_cons, Mixed.word, List.map_flatMap, List.map_replicate,
    axis, coordinateDirections, List.map_nil, List.cons_append, List.nil_append] using he

theorem LocalSquare.cutoff (hf : LocalSquare Ω f) (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Ω : Set (Domain d))) :
    MemLp (fun x => η x • f x) 2 volume := by
  have he : (fun x => η x • f x) = η • (tsupport η).indicator f := by
    funext x
    by_cases h : x ∈ tsupport η
    · simp [h]
    · simp [h, image_eq_zero_of_notMem_tsupport h]
  rw [he]
  have h := (memLp_indicator_iff_restrict (isClosed_tsupport η).measurableSet).mpr
    (hf _ hs hk)
  exact h.smul (hη.continuous.memLp_top_of_hasCompactSupport hk _)

/-- Test the original weak derivative with the product of the cutoff and
the ambient test. This gives the global product rule directly. -/
theorem HasWeakDeriv.compact_product {v : Domain d} (hd : HasWeakDeriv volume Ω [v] f g)
    (hf : LocalSquare Ω f) (hg : LocalSquare Ω g) (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Ω : Set (Domain d))) :
    HasWeakDeriv volume ⊤ [v] (fun x => η x • f x)
      (fun x => η x • g x + fderiv ℝ η x v • f x) := by
  let dη (x : Domain d) := fderiv ℝ η x v
  have hc : ContDiff ℝ ∞ dη := (hη.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const
  have ht : tsupport dη ⊆ tsupport η := tsupport_fderiv_apply_subset ℝ v
  have hk' : HasCompactSupport dη :=
    (show IsCompact (tsupport η) from hk).of_isClosed_subset (isClosed_tsupport _) ht
  have ha := ((hf.cutoff hη hk hs).locallyIntegrable (by norm_num)).locallyIntegrableOn
    ((⊤ : Opens (Domain d)) : Set (Domain d))
  have hb := ((hg.cutoff hη hk hs).locallyIntegrable (by norm_num)).locallyIntegrableOn
    ((⊤ : Opens (Domain d)) : Set (Domain d))
  have hc' := ((hf.cutoff hc hk' (ht.trans hs)).locallyIntegrable
    (by norm_num)).locallyIntegrableOn ((⊤ : Opens (Domain d)) : Set (Domain d))
  refine ⟨ha, hb.add hc', fun φ => ?_⟩
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨fun x => φ x * η x, φ.contDiff.mul hη, hk.mul_left, tsupport_mul_subset_right.trans hs⟩
  have h₁ : (∫ x, ψ x • g x) = ∫ x, φ x • (η x • g x) := by
    apply integral_congr_ae
    exact .of_forall fun x => mul_smul (φ x) (η x) (g x)
  have h₂ : (∫ x, testD [v] ψ x • f x) = (∫ x, φ x • (dη x • f x)) +
      ∫ x, testD [v] φ x • (η x • f x) := by
    rw [← integral_add (integrable_test_smul hc' φ) (integrable_test_smul ha (testD [v] φ))]
    apply integral_congr_ae
    filter_upwards with x
    rw [testD_cons, testD_cons, testD_nil, testD_nil]
    change fderiv ℝ (fun y => φ y * η y) x v • f x = _
    rw [fderiv_fun_mul (φ.contDiff.differentiable (by simp) x)
      (hη.differentiable (by simp) x), add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      add_smul, mul_smul, mul_comm (η x), mul_smul]
  change (∫ x, φ x • (η x • g x + dη x • f x)) = _
  simp_rw [smul_add]
  rw [integral_add (integrable_test_smul hb φ) (integrable_test_smul hc' φ),
    ← h₁, hd.equation ψ, h₂]
  simp only [List.length_singleton, pow_one, neg_smul, one_smul]
  abel

theorem AllLocalPartials.cutoff_word (hf : AllLocalPartials Ω f) (hf₀ : LocalSquare Ω f)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Ω : Set (Domain d)))
    (w : List (Fin d)) :
    ∃ g, MemLp g 2 volume ∧ HasWeakDeriv volume ⊤ (w.map axis) (fun x => η x • f x) g := by
  induction w generalizing f η with
  | nil =>
    have h := hf₀.cutoff hη hk hs
    exact ⟨_, h, HasWeakDeriv.refl ((h.locallyIntegrable (by norm_num)).locallyIntegrableOn _)⟩
  | cons i w ih =>
    obtain ⟨g, hg, hg', hd⟩ := hf.step i
    let dη (x : Domain d) := fderiv ℝ η x (axis i)
    have hc : ContDiff ℝ ∞ dη :=
      (hη.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const
    have ht : tsupport dη ⊆ tsupport η := tsupport_fderiv_apply_subset ℝ _
    have hk' : HasCompactSupport dη :=
      (show IsCompact (tsupport η) from hk).of_isClosed_subset (isClosed_tsupport _) ht
    obtain ⟨u, hu, hu'⟩ := ih hg' hg hη hk hs
    obtain ⟨v, hv, hv'⟩ := ih hf hf₀ hc hk' (ht.trans hs)
    exact ⟨_, hu.add hv, (hd.compact_product hf₀ hg hη hk hs).append (hu'.add hv')⟩

theorem AllLocalPartials.cutoff_L2 (hf : AllLocalPartials Ω f) (hf₀ : LocalSquare Ω f)
    (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Ω : Set (Domain d)))
    (m : ℕ) : HasL2Partials m ((hf₀.cutoff hη hk hs).toLp _) := by
  intro α _
  obtain ⟨g, hg, hd⟩ := hf.cutoff_word hf₀ hη hk hs (Mixed.word α)
  have he : (Mixed.word α).map axis = coordinateDirections α := by
    simp only [Mixed.word, axis, List.map_flatMap, List.map_replicate, coordinateDirections]
  rw [he] at hd
  exact ⟨hg.toLp _, hd.congr (ae_restrict_of_ae (hf₀.cutoff hη hk hs).coeFn_toLp.symm)
    (ae_restrict_of_ae hg.coeFn_toLp.symm)⟩

end Curvature.Sobolev
