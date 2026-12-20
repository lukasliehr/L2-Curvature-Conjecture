import Curvature.Harmonic.RestrictedMetric

/-!
# Distance on a connected component

In `st:x3-019:component`, lift the ambient curve only on the closed
parameter interval. The integral is unchanged since ordinary derivatives
agree throughout the interior and the endpoints have measure zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

theorem elength_val {γ : ℝ → U} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) :
    hg.elength (Subtype.val ∘ γ) 0 1 = (restrict_riemannian hg U).elength γ 0 1 := by
  rw [hg.elength_eq, (restrict_riemannian hg U).elength_eq, ← restrict_Ioo_eq_restrict_Icc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hd := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  have hv := (contMDiff_subtype_val («I» := I) (U := U) (n := ∞) (γ t)).mdifferentiableAt (by simp)
  rw [hg.speed_eq, (restrict_riemannian hg U).speed_eq, mfderiv_comp _ hv hd,
    inclusion_derivative]
  rfl

theorem ambient_le_restricted (x y : U) :
    hg.edist x.val y.val ≤ (restrict_riemannian hg U).edist x y := by
  by_contra! h
  obtain ⟨γ,hx,hy,hd,hl⟩ := (restrict_riemannian hg U).exists_smooth_lt h
  have hc : ContMDiffOn 𝓘(ℝ) I 1 (Subtype.val ∘ γ) (Icc 0 1) :=
    contMDiff_subtype_val.comp_contMDiffOn hd
  have he := hg.edist_le_elength zero_le_one hc
  rw [elength_val hg U hd,Function.comp_apply,Function.comp_apply,hx,hy] at he
  exact hl.not_ge he

omit [IsManifold I ∞ M] in
theorem lift_curve (x : U) {γ : ℝ → M}
    (hd : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) (hγ : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ U) :
    ∃ c : ℝ → U, ContMDiffOn 𝓘(ℝ) I 1 c (Icc 0 1) ∧ EqOn (Subtype.val ∘ c) γ (Icc 0 1) := by
  classical
  let c (t : ℝ) : U := if h : γ t ∈ U then ⟨γ t,h⟩ else x
  have he : EqOn (Subtype.val ∘ c) γ (Icc 0 1) := fun t ht => by simp [c,hγ t ht]
  have hc : ContMDiffOn 𝓘(ℝ) I 1 (Subtype.val ∘ c) (Icc 0 1) := hd.congr he
  refine ⟨c,fun t ht => ?_,he⟩
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp 𝓘(ℝ) I 1) c (Icc 0 1) t).mp (hc t ht)

theorem elength_congr {γ c : ℝ → M} (h : EqOn γ c (Icc (0:ℝ) 1)) :
    hg.elength γ 0 1 = hg.elength c 0 1 := by
  rw [hg.elength_eq, hg.elength_eq, ← restrict_Ioo_eq_restrict_Icc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have he := h.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)
  rw [hg.speed_eq,hg.speed_eq,he.mfderiv_eq, he.eq_of_nhds]

variable (p : M)
local notation "N" => componentDomain X p

theorem component_edist (x y : N) :
    (restrict_riemannian hg N).edist x y = hg.edist x.val y.val := by
  refine le_antisymm ?_ (ambient_le_restricted hg N _ _)
  by_contra! h
  obtain ⟨γ,hx,hy,hd,hl⟩ := hg.exists_smooth_lt h
  have hs : IsClopen (connectedComponent p) := ⟨isClosed_connectedComponent,charted_component_open X p⟩
  have hγ : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ N := by
    have hc := isPreconnected_Icc.image γ hd.continuousOn
    have hi := hc.subset_connectedComponent ⟨0,left_mem_Icc.mpr zero_le_one,hx⟩
    exact fun t ht => hs.connectedComponent_subset x.property (hi ⟨t,ht,rfl⟩)
  obtain ⟨c,hc,he⟩ := lift_curve N x hd hγ
  have h₀ : c 0 = x := Subtype.ext ((he (left_mem_Icc.mpr zero_le_one)).trans hx)
  have h₁ : c 1 = y := Subtype.ext ((he (right_mem_Icc.mpr zero_le_one)).trans hy)
  have hh := (restrict_riemannian hg N).edist_le_elength zero_le_one hc
  rw [h₀,h₁,← elength_val hg N hc, elength_congr hg he] at hh
  exact hl.not_ge hh

omit [IsManifold I ∞ M] in
theorem component_clopen : IsClopen (N : Set M) :=
  ⟨isClosed_connectedComponent,charted_component_open X p⟩

variable [T2Space M]

theorem component_ball (x : N) (r : ℝ) :
    Subtype.val '' (restrict_riemannian hg N).spatialBall x r = hg.spatialBall x.val r := by
  have he : (restrict_riemannian hg N).spatialBall x r =
      Subtype.val ⁻¹' hg.spatialBall x.val r :=
    Set.ext fun y => by
      change (restrict_riemannian hg N).edist x y < _ ↔ hg.edist x.val y.val < _
      rw [component_edist]
  rw [he,image_preimage_eq_of_subset]
  rw [Subtype.range_coe]
  exact (hg.spatialBall_subset_component _ _).trans
    ((component_clopen p).connectedComponent_subset x.property)

theorem component_closedBall (x : N) (r : ℝ) :
    Subtype.val '' closedBall (restrict_riemannian hg N) x r = closedBall hg x.val r := by
  have he : closedBall (restrict_riemannian hg N) x r =
      Subtype.val ⁻¹' closedBall hg x.val r :=
    Set.ext fun y => by
      simp only [closedBall,mem_setOf_eq,mem_preimage]
      rw [component_edist hg p x y]
  rw [he,image_preimage_eq_of_subset]
  rw [Subtype.range_coe]
  exact fun y hy => (component_clopen p).connectedComponent_subset x.property
    ((hg.edist_lt_top_iff _ _).mp (hy.2.trans_lt ENNReal.ofReal_lt_top))

end Curvature.Harmonic
