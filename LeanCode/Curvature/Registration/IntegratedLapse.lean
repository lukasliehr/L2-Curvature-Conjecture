import Curvature.Introduction.Development.Basic
import Curvature.Green.Conventions.Distance
import Curvature.Einstein.IntegralOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrated lapse along labelled normal segments

For Step 3 of `st:fd217-1:registration`, use the compact exhaustion
of the labels as a countable basis of their cocompact filter. A
pointwise-in-time limit then suffices for dominated convergence in
the closed time interval. The remaining labels lie in a compact set
where the positive lapse has a uniform positive lower bound.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b : ℝ}

private theorem label_cocompact (D : MaximalData) :
    (cocompact D.M).IsCountablyGenerated := by
  letI : LocallyCompactSpace D.M := ChartedSpace.locallyCompactSpace X D.M
  let K := CompactExhaustion.choice D.M
  have hK : (cocompact D.M).HasBasis (fun _ : ℕ => True) (fun n => (K n)ᶜ) := by
    constructor
    intro W
    rw [Filter.mem_cocompact]
    constructor
    · rintro ⟨A,hA,hW⟩
      obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hA
      exact ⟨n,trivial,(compl_subset_compl.mpr hn).trans hW⟩
    · rintro ⟨n,_,hn⟩
      exact ⟨K n,K.isCompact n,hn⟩
  exact hK.isCountablyGenerated

theorem rate_cocompact {s : ℝ} (hs : s ∈ J.carrier) :
    Tendsto (fun x => d.product.rate x s) (cocompact D.M) (𝓝 1) := by
  rw [Green.cocompact_iff]
  intro ε hε
  let u : J := ⟨s,hs⟩
  let e := d.product.diffeo d.space u
  obtain ⟨K,hK,h⟩ := d.asymptotic u ε hε
  refine ⟨e.symm '' K,hK.image e.symm.continuous,fun x hx => h (e x) ?_⟩
  exact fun hy => hx ⟨e x,hy,e.symm_apply_apply x⟩

def lapseDeficit (b : ℝ) (x : D.M) : ℝ :=
  ∫ v in Icc (0:ℝ) b, 1 - d.product.rate x v

theorem rate_integrable (hJ : Icc (0:ℝ) b ⊆ J.carrier) (x : D.M) :
    IntegrableOn (d.product.rate x) (Icc (0:ℝ) b) :=
  ((d.product.rate_positive d.space x).continuous.mono hJ).integrableOn_Icc

theorem rate_integral_eq (hb : 0 ≤ b) (hJ : Icc (0:ℝ) b ⊆ J.carrier) (x : D.M) :
    (∫ v in Icc (0:ℝ) b, d.product.rate x v) = b - d.lapseDeficit b x := by
  rw [lapseDeficit,integral_sub (integrable_const _) (d.rate_integrable hJ x),
    Einstein.integral_constant hb,mul_one,sub_sub_cancel]

theorem lapseDeficit_limit (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hu : ∀ v ∈ Icc (0:ℝ) b, ∀ x, d.product.rate x v ≤ 1) :
    Tendsto (d.lapseDeficit b) (cocompact D.M) (𝓝 0) := by
  letI := label_cocompact D
  let μ := volume.restrict (Icc (0:ℝ) b)
  let f := fun (x : D.M) v => 1 - d.product.rate x v
  have hm (x) : AEStronglyMeasurable (f x) μ :=
    ((integrable_const (1:ℝ)).sub (d.rate_integrable hJ x)).aestronglyMeasurable
  have hd (x) : ∀ᵐ v ∂μ, ‖f x v‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hh := (d.product.rate_positive d.space x).positive v (hJ hv)
    rw [Real.norm_of_nonneg (show 0 ≤ f x v from sub_nonneg.mpr (hu v hv x))]
    exact sub_le_self _ hh.le
  have hl : ∀ᵐ v ∂μ, Tendsto (fun x => f x v) (cocompact D.M) (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    simpa only [sub_self,f] using (d.rate_cocompact (hJ hv)).const_sub 1
  have he := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := f)
    (f := fun _ => 0) (fun _ => 1) (.of_forall hm) (.of_forall hd) (integrable_const _) hl
  rw [integral_zero] at he
  exact he

theorem rate_compact_lower (hb : 0 ≤ b) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    {K : Set D.M} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v ∈ Icc (0:ℝ) b, c ≤ d.product.rate x v := by
  rcases K.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  let B : Set J := Subtype.val ⁻¹' Icc (0:ℝ) b
  have hB : IsCompact B := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hJ)]
    exact isCompact_Icc
  have hn : (B ×ˢ K).Nonempty := ⟨(⟨0,J.zero⟩,x),⟨le_rfl,hb⟩,hx⟩
  have hc : Continuous (fun z : J × D.M => d.product.rate z.2 z.1.val) :=
    d.space.slab.lapse_continuous.comp d.product.homeo.continuous
  obtain ⟨z,hz,hmin⟩ := (hB.prod hK).exists_isMinOn hn hc.continuousOn
  exact ⟨_,(d.product.rate_positive d.space z.2).positive z.1.val z.1.property,
    fun y hy v hv => hmin (a := (⟨v,hJ hv⟩,y)) ⟨hv,hy⟩⟩

/-- The lower bound is uniform over all labels. A pair of
developments can use the minimum of the two resulting constants. -/
theorem integrated_lapse (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hu : ∀ v ∈ Icc (0:ℝ) b, ∀ x, d.product.rate x v ≤ 1) :
    Tendsto (d.lapseDeficit b) (cocompact D.M) (𝓝 0) ∧
    ∃ L : ℝ, 0 < L ∧ L ≤ b/2 ∧ ∀ x, L ≤ ∫ v in Icc (0:ℝ) b, d.product.rate x v := by
  have hl := d.lapseDeficit_limit hJ hu
  obtain ⟨K,hK,h⟩ := Filter.mem_cocompact.mp (hl (gt_mem_nhds (half_pos hb)))
  obtain ⟨c,hc,hmin⟩ := d.rate_compact_lower hb.le hJ hK
  refine ⟨hl,min (b/2) (b*c),lt_min (half_pos hb) (mul_pos hb hc),min_le_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ K
  · refine (min_le_right _ _).trans ?_
    rw [← Einstein.integral_constant hb.le c]
    exact Einstein.integral_order continuousOn_const
      ((d.product.rate_positive d.space x).continuous.mono hJ) (hmin x hx)
  · have hh : d.lapseDeficit b x < b/2 := h hx
    rw [d.rate_integral_eq hb.le hJ]
    exact (min_le_left _ _).trans (by linarith)

end Curvature.Development
