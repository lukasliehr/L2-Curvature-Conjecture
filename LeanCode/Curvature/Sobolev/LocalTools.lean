import Curvature.Analysis.Partition
import Curvature.Sobolev.Coordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Local cutoffs and closure of weak derivatives

Part 5, `st:fm027-1:local-tools`. Compactly supported test integrals are
continuous for local L² convergence. The conclusion works for ordered
directional lists and hence for the Cartesian multi-indices.
-/

noncomputable section

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Distributions Topology

namespace Curvature.Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)}

/-- A test cutoff, including the empty compact set. -/
theorem local_cutoff {K : Set (Domain d)} (hk : IsCompact K) (hK : K ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∃ W : Set (Domain d), IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ∀ x ∈ W, χ x = 1) ∧
      (K = ∅ → χ = 0) := by
  obtain ⟨χ,hc,hn,hk',hs,⟨W,ho,hw,hχ⟩,he⟩ := euclidean_cutoff hk Ω.isOpen hK
  refine ⟨⟨χ,hc,hk',hs⟩,hn,⟨W ∩ Ω,ho.inter Ω.isOpen,subset_inter hw hK,inter_subset_right,
    fun x hx ↦ hχ x hx.1⟩,?_⟩
  intro h
  ext x
  exact congrFun (he h) x

variable {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {F G : ι → Domain d → E} {f g : Domain d → E}

/-- Convergence on each compact subset, including L² membership of the limit.
The approximants need only be locally integrable in the closure argument. -/
def TendstoLocalL2 (Ω : Opens (Domain d)) (F : ι → Domain d → E)
    (l : Filter ι) (f : Domain d → E) : Prop :=
  ∀ K ⊆ (Ω : Set (Domain d)), IsCompact K →
    MemLp f 2 (volume.restrict K) ∧
    Tendsto (fun n ↦ eLpNorm (F n - f) 2 (volume.restrict K)) l (𝓝 0)

theorem TendstoLocalL2.of_restrict (hf : MemLp f 2 (volume.restrict (Ω : Set (Domain d))))
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) 2 (volume.restrict (Ω : Set (Domain d)))) l (𝓝 0)) :
    TendstoLocalL2 Ω F l f := by
  intro K hK _
  have hm := Measure.restrict_mono_set (volume : Measure (Domain d)) hK
  exact ⟨hf.mono_measure hm, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ ↦ zero_le) fun _ ↦ eLpNorm_mono_measure _ hm⟩

theorem TendstoLocalL2.of_global (hf : MemLp f 2)
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) 2 volume) l (𝓝 0)) : TendstoLocalL2 Ω F l f :=
  of_restrict (hf.restrict _) (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ ↦ zero_le) fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem TendstoLocalL2.locallyIntegrable (h : TendstoLocalL2 Ω F l f) :
    LocallyIntegrableOn f Ω volume := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hK hk ↦ ?_
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  exact (h K hK hk).1.integrable (by norm_num)

variable [NormedSpace ℝ E]

theorem TendstoLocalL2.test_integral (h : TendstoLocalL2 Ω F l f)
    (hF : ∀ i, LocallyIntegrableOn (F i) Ω volume) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun i ↦ ∫ x, φ x • F i x) l (𝓝 (∫ x, φ x • f x)) := by
  let μ : Measure (Domain d) := volume.restrict (tsupport φ)
  have hp : MemLp φ 2 μ := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  obtain ⟨hf,ht⟩ := h (tsupport φ) φ.tsupport_subset φ.hasCompactSupport
  have he := ENNReal.Tendsto.const_mul (a := eLpNorm φ 2 μ) ht (Or.inr hp.2.ne)
  rw [mul_zero] at he
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ ↦ zero_le) ?_
  intro i
  have hm : Integrable (F i) μ :=
    (hF i).integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport
  have ho : (∫ x, φ x • F i x - φ x • f x) = ∫ x, φ x • (F i - f) x ∂μ := by
    simp only [Pi.sub_apply, smul_sub]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul, sub_self]
  dsimp only
  rw [← integral_sub (integrable_test_smul (hF i) φ)
    (integrable_test_smul h.locallyIntegrable φ), ho]
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2)
    (hm.aestronglyMeasurable.sub hf.1) hp.1

theorem HasWeakDeriv.closed [l.NeBot] {vs : List (Domain d)}
    (h : ∀ i, HasWeakDeriv volume Ω vs (F i) (G i))
    (hf : TendstoLocalL2 Ω F l f) (hg : TendstoLocalL2 Ω G l g) :
    HasWeakDeriv volume Ω vs f g := by
  refine ⟨hf.locallyIntegrable, hg.locallyIntegrable, fun φ ↦ ?_⟩
  have h₁ := hg.test_integral (fun i ↦ (h i).target) φ
  have h₂ := (hf.test_integral (fun i ↦ (h i).source) (testD vs φ)).const_smul
    ((-1 : ℝ) ^ vs.length)
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i ↦ ((h i).equation φ).symm))

theorem closed_weak_partials [l.NeBot] (s : ℕ)
    {U : ι → MultiIndex d → Domain d → E} {u : MultiIndex d → Domain d → E}
    (hf : TendstoLocalL2 Ω F l f)
    (h : ∀ α : MultiIndex d, (∑ j, α j) ∈ Icc 1 s →
      ∀ i, HasWeakPartial Ω α (F i) (U i α))
    (hu : ∀ α : MultiIndex d, (∑ j, α j) ∈ Icc 1 s →
      TendstoLocalL2 Ω (fun i ↦ U i α) l (u α)) :
    ∀ α : MultiIndex d, (∑ j, α j) ∈ Icc 1 s → HasWeakPartial Ω α f (u α) :=
  fun α ha ↦ HasWeakDeriv.closed (h α ha) hf (hu α ha)

end Curvature.Sobolev
