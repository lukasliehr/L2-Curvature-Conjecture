import Curvature.Measure.Mollifier.Translation
import Curvature.Analysis.Partition

/-!
# Smooth compact tests on an open set

The density assertion of `st:fm030-1:weak-coordinates` holds at every
finite exponent at least one. Take a compact exhaustion, then multiply
global smooth approximations by cutoffs equal to one on the successive
compact sets. Both empty and unbounded domains are allowed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph

open Sobolev

abbrev X := Domain 3

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {Ω : Opens X} {f : X → E}

private theorem tail (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p (volume.restrict (Ω : Set X)))
    (K : ℕ → Set X) (hm : ∀ n, MeasurableSet (K n))
    (hK : ∀ x ∈ Ω, ∀ᶠ n in atTop, x ∈ K n) :
    Tendsto (fun n => eLpNorm ((K n)ᶜ.indicator f) p (volume.restrict (Ω : Set X)))
      atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set X)
  let g := fun x => ‖f x‖ₑ ^ p.toReal
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have hg : AEMeasurable g μ := hf.1.enorm.pow_const _
  have h := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := μ) (l := atTop) (F := fun n => (K n)ᶜ.indicator g) (f := fun _ => 0) g
    (.of_forall fun n => hg.indicator (hm n).compl)
    (.of_forall fun _ => .of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hpt.ne).mp hf.2).ne
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      EventuallyEq.tendsto ((hK x hx).mono fun n hn => indicator_of_notMem
        (show x ∉ (K n)ᶜ from not_not.mpr hn) _))
  simp_rw [lintegral_indicator (hm _).compl,lintegral_zero] at h
  have h' := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h
  rw [ENNReal.zero_rpow_of_pos (by have := ENNReal.toReal_pos hp₀ hpt.ne; positivity)] at h'
  simp_rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm _).compl,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpt.ne]
  exact h'

variable [NormedSpace ℝ E]

theorem test_density (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p (volume.restrict (Ω : Set X))) :
    ∃ φ : ℕ → 𝓓(Ω,E), Tendsto (fun n =>
      eLpNorm (⇑(φ n) - f) p (volume.restrict (Ω : Set X))) atTop (𝓝 0) := by
  classical
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let S := CompactExhaustion.choice Ω
  let K := fun n => (Subtype.val : Ω → X) '' S n
  have hk (n) : IsCompact (K n) := (S.isCompact n).image continuous_subtype_val
  have hs (n) : K n ⊆ Ω := by rintro x ⟨z,_,rfl⟩; exact z.property
  have hall (x) (hx : x ∈ Ω) : ∀ᶠ n in atTop, x ∈ K n :=
    (eventually_ge_atTop (S.find ⟨x,hx⟩)).mono fun _ hn =>
      ⟨⟨x,hx⟩,S.subset hn (S.mem_find _),rfl⟩
  have ht := tail hp hpt hf K (fun n => (hk n).measurableSet) hall
  choose η hη hr hc hu hw _ using fun n => euclidean_cutoff (hk n) Ω.isOpen (hs n)
  have he (n) (x) (hx : x ∈ K n) : η n x = 1 := by
    obtain ⟨_,_,hi,he⟩ := hw n
    exact he _ (hi hx)
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hm := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet).mpr hf
  choose ψ hψ using fun n => exists_test_approximation hp hpt hm
    (by unfold ε; positivity : 0 < ε n)
  let φ : ℕ → 𝓓(Ω,E) := fun n => ⟨fun x => η n x • ψ n x,(hη n).smul (ψ n).contDiff,
    (hc n).smul_right,(tsupport_smul_subset_left _ _).trans (hu n)⟩
  have hε : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨φ,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => ENNReal.ofReal (ε n) +
      eLpNorm ((K n)ᶜ.indicator f) p (volume.restrict (Ω : Set X))) atTop (𝓝 0) by
        simpa only [add_zero] using hε.add ht) (fun _ => zero_le) ?_⟩
  intro n
  let μ := volume.restrict (Ω : Set X)
  let u := fun x => η n x • (ψ n x - f x)
  let v := fun x => (η n x - 1) • f x
  have H : ⇑(φ n) - f = u + v := by
    funext x
    change η n x • ψ n x - f x = η n x • (ψ n x - f x) + (η n x - 1) • f x
    rw [smul_sub,sub_smul,one_smul]
    abel
  dsimp only
  rw [H]
  have hmu : AEStronglyMeasurable u μ :=
    (hη n).continuous.aestronglyMeasurable.smul ((ψ n).continuous.aestronglyMeasurable.sub hf.1)
  have hmv : AEStronglyMeasurable v μ :=
    ((hη n).continuous.sub continuous_const).aestronglyMeasurable.smul hf.1
  apply (eLpNorm_add_le hmu hmv hp).trans
  apply add_le_add
  · refine (eLpNorm_mono_ae ?_).trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hψ n).le)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    dsimp only [u,Pi.sub_apply]
    rw [indicator_of_mem hx,norm_smul,Real.norm_of_nonneg (hr _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr _ _).2
  · apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ K n
    · simp [v,he n x hx,hx]
    rw [indicator_of_mem (show x ∈ (K n)ᶜ from hx),show v x = _ from rfl,norm_smul,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith [(hr n x).1],by linarith [(hr n x).2]⟩)

theorem l4_density (hf : MemLp f 4 (volume.restrict (Ω : Set X))) :
    ∃ φ : ℕ → 𝓓(Ω,E), Tendsto (fun n =>
      eLpNorm (⇑(φ n) - f) 4 (volume.restrict (Ω : Set X))) atTop (𝓝 0) :=
  test_density (by norm_num) (by norm_num) hf

end Curvature.Graph
