import Curvature.Harmonic.Buffered.Metric
import Curvature.Harmonic.LimitNotation
import Curvature.Harmonic.ChartInclusion

/-!
# The open coordinate domains in the local lapse argument

For `st:global-maximal:lapse-W2`, restrict the chart to preimages of
Euclidean balls. The lower inclusion puts the closed ball of radius
2ρ in the target, keeping the whole compact closure inside the chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X IsHarmonicChart)
open Harmonic.LimitNotation (ε₁)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] (χ : OpenPartialHomeomorph M X) {r s : ℝ}

def domain (r : ℝ) : Opens M :=
  ⟨χ.source ∩ χ ⁻¹' ball 0 r,χ.isOpen_inter_preimage isOpen_ball⟩

theorem domain_mono (h : r ≤ s) : domain χ r ≤ domain χ s :=
  fun _ hx => ⟨hx.1,ball_subset_ball h hx.2⟩

theorem domain_source (r : ℝ) : (domain χ r : Set M) ⊆ χ.source := inter_subset_left

theorem domain_image (ht : ball (0:X) r ⊆ χ.target) :
    χ '' (domain χ r : Set M) = ball 0 r := by
  refine subset_antisymm (image_subset_iff.mpr (fun _ hx => hx.2)) ?_
  intro y hy
  exact ⟨χ.symm y,⟨χ.map_target (ht hy),by rw [mem_preimage,χ.right_inv (ht hy)]; exact hy⟩,
    χ.right_inv (ht hy)⟩

theorem domain_eq (ht : ball (0:X) r ⊆ χ.target) :
    (domain χ r : Set M) = χ.symm '' ball 0 r := by
  rw [← domain_image χ ht,image_image]
  exact (Set.image_congr (show EqOn (χ.symm ∘ χ) id (domain χ r : Set M) from
    fun _ hx => χ.left_inv hx.1) |>.trans (image_id _)).symm

variable [ChartedSpace X M] [IsManifold I ∞ M] [T2Space M] {χ}
    {g : BilinearField I M} {hg : IsRiemannian I g} {p : M} {ρ : ℝ}
    (hρ : 0 < ρ) (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hK : IsCompact (Harmonic.closedBall hg p (4*ρ)))

include hρ hχ in
theorem center_mem : p ∈ domain χ (ρ/2) := by
  letI := hg.emetric
  constructor
  · rw [hχ.source]
    change EDist.edist p p < ENNReal.ofReal (4*ρ)
    rw [edist_self]
    exact ENNReal.ofReal_pos.mpr hχ.positive
  · rw [mem_preimage,hχ.centered]
    exact mem_ball_self (half_pos hρ)

def chartScale : ℝ := Real.exp (1/20)

theorem one_le_chartScale : 1 ≤ chartScale := Real.one_le_exp_iff.mpr (by norm_num)

theorem chartScale_le : chartScale ≤ 2 := by
  have hp := Real.add_one_le_exp (-(1/20:ℝ))
  rw [Real.exp_neg] at hp
  rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (zero_lt_one.trans_le one_le_chartScale)]
  exact le_trans (by norm_num : (2:ℝ)⁻¹ ≤ -(1/20:ℝ)+1) hp

include hχ in
omit [T2Space M] in
theorem scale_comparison : Harmonic.Comparison g χ chartScale := by
  intro y hy v
  have hh := hχ.comparison y hy v
  rw [chartScale,← Real.exp_neg]
  have hε := Harmonic.LimitNotation.ε₁_le
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hε)) (sq_nonneg _)).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) (sq_nonneg _))⟩

include hχ in
omit [T2Space M] in
theorem chart_comparison : Green.Comparison g χ χ.source chartScale := by
  refine ⟨Subset.rfl,one_le_chartScale,?_⟩
  rw [χ.image_source_eq_target]
  exact scale_comparison hχ

include hχ hK

theorem lower_target : ball (0:X) (4*ρ / Real.sqrt chartScale) ⊆ χ.target :=
  Harmonic.lower_inclusion hg hχ.atlas (zero_lt_one.trans_le one_le_chartScale)
    hχ.positive hχ.source hχ.centered (fun y hy v => (scale_comparison hχ y hy v).2) hK

theorem closed_target : Metric.closedBall (0:X) (2*ρ) ⊆ χ.target := by
  have hρ : 0 < ρ := by linarith [hχ.positive]
  have hp := zero_lt_one.trans_le one_le_chartScale
  have hb : Real.sqrt chartScale < 2 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr (by linarith [chartScale_le])
  refine (closedBall_subset_ball ?_).trans (lower_target hχ hK)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hp)]
  nlinarith

theorem ball_target : ball (0:X) (2*ρ) ⊆ χ.target :=
  ball_subset_closedBall.trans (closed_target hχ hK)

theorem compact_closure :
    IsCompact (closure (domain χ (2*ρ) : Set M)) ∧ closure (domain χ (2*ρ) : Set M) ⊆ χ.source := by
  have hc := (isCompact_closedBall (0:X) (2*ρ)).image_of_continuousOn
    (χ.symm.continuousOn.mono (closed_target hχ hK))
  have hs : closure (domain χ (2*ρ) : Set M) ⊆ χ.symm '' Metric.closedBall 0 (2*ρ) := by
    rw [domain_eq χ (ball_target hχ hK)]
    exact closure_minimal (image_mono ball_subset_closedBall) hc.isClosed
  exact ⟨hc.of_isClosed_subset isClosed_closure hs,hs.trans (image_subset_iff.mpr
    fun _ hy => χ.map_target (closed_target hχ hK hy))⟩

include hρ in
theorem connected : ConnectedSpace (domain χ ρ) := by
  have ht := (ball_subset_ball (by linarith : ρ ≤ 2*ρ)).trans (ball_target hχ hK)
  apply isConnected_iff_connectedSpace.mp
  rw [domain_eq χ ht]
  exact ((convex_ball _ _).isConnected ⟨0,mem_ball_self hρ⟩).image _ (χ.symm.continuousOn.mono ht)

include hρ in
theorem restricted_chart :
    ∃ ξ : OpenPartialHomeomorph (domain χ ρ) X, ξ ∈ maximalAtlas I ∞ (domain χ ρ) ∧
      ξ.source = univ ∧ ξ.target = ball 0 ρ ∧
      Green.Comparison (Harmonic.restrictMetric (domain χ ρ) g) ξ univ chartScale := by
  let U := domain χ ρ
  have hn : Nonempty U := ⟨⟨p,domain_mono χ (half_le_self hρ.le) (center_mem hρ hχ)⟩⟩
  let ξ := χ.subtypeRestr (s := U) hn
  have hs : ξ.source = univ := by
    rw [show ξ.source = Subtype.val ⁻¹' χ.source from χ.subtypeRestr_source hn]
    exact eq_univ_of_forall (fun x => x.property.1)
  have hc : ξ ∈ maximalAtlas I ∞ U := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    constructor
    · exact (contMDiffOn_of_mem_maximalAtlas hχ.atlas).comp contMDiff_subtype_val.contMDiffOn
        (fun z _ => z.property.1)
    · have h : ContMDiffOn I I ∞ (Subtype.val ∘ ξ.symm) ξ.target :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hχ.atlas).mono (χ.subtypeRestr_target_subset hn)).congr
          (χ.subtypeRestr_symm_eqOn hn).symm
      exact fun y hy => (ContMDiffWithinAt.subtypeVal_comp_iff U ξ.symm _ _).mp (h y hy)
  have ht := (ball_subset_ball (by linarith : ρ ≤ 2*ρ)).trans (ball_target hχ hK)
  have he : ξ.target = ball 0 ρ := by
    rw [← ξ.image_source_eq_target,hs,← domain_image χ ht]
    exact (show ξ '' univ = χ '' (Subtype.val '' (univ : Set U)) by rw [image_image]; rfl).trans
      (by rw [image_univ,Subtype.range_coe])
  refine ⟨ξ,hc,hs,he,hs.ge,one_le_chartScale,?_⟩
  rintro _ ⟨x,_,rfl⟩ v
  have hx : x ∈ ξ.source := hs.symm ▸ mem_univ x
  rw [Harmonic.inclusion_coefficients U hc hx hχ.atlas x.property.1 (fun _ _ => rfl)]
  exact scale_comparison hχ _ (χ.map_source x.property.1) v

end Curvature.Green.LogLapse
