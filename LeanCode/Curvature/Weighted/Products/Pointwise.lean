import Curvature.Weighted.Products.Rescale

/-!
# Weighted pointwise bound and uniform decay

`sc:weighted:products` (1). The bound is localized to every region
containing the image of the cutoff support. Consequently it controls
the full exterior supremum, with an explicit tail tending to zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

namespace Pointwise

/-- Scalar coefficient of one term of the weak product formula. -/
def coefficient (a b : Index) (y : X) : ℝ :=
  (binomial a b : ℝ) * derivs axis (a - b) θ y

theorem coefficient_continuous (a b : Index) : Continuous (coefficient a b) := by
  have hc : Continuous (derivs axis (a - b) θ) := continuousOn_univ.mp
    (smooth_derivs axis unit_cutoff.1.contDiffOn isOpen_univ _).continuousOn
  exact continuous_const.mul hc

def coeffBound (a b : Index) : ℝ :=
  (disk_compact.exists_bound_of_continuousOn (coefficient_continuous a b).continuousOn).choose

theorem coeff_le (a b : Index) {y : X} (hy : y ∈ disk) :
    ‖coefficient a b y‖ ≤ coeffBound a b :=
  (disk_compact.exists_bound_of_continuousOn
    (coefficient_continuous a b).continuousOn).choose_spec y hy

def derivativeConstant (δ : ℝ) (a : Index) : ℝ≥0∞ :=
  ∑ b ∈ subindices a, ENNReal.ofReal (coeffBound a b) * ENNReal.ofReal (comparison δ b)

theorem derivativeConstant_lt_top (δ : ℝ) (a : Index) : derivativeConstant δ a < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

def totalConstant (δ : ℝ) : ℝ≥0∞ := ∑ a : JetIndex 2, derivativeConstant δ a.val

theorem totalConstant_lt_top (δ : ℝ) : totalConstant δ < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => derivativeConstant_lt_top _ _

section Multiply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {f : X → E} {a : Index}

theorem cutoff_terms (hf : LocalSobolev ⊤ 2 f) (ha : degree a ≤ 2) :
    derivative ⊤ a (fun y => θ y • f y) =ᵐ[volume]
      ∑ b ∈ subindices a, (fun y => coefficient a b y • derivative ⊤ b f y) := by
  rw [← vol_top]
  refine (hf.product_formula unit_cutoff.1.contDiffOn ha).trans (.of_forall fun x => ?_)
  rw [productPartial, Finset.sum_apply]
  simp only [coefficient, mul_smul, Nat.cast_smul_eq_nsmul]

theorem cutoff_bound (hf : LocalSobolev ⊤ 2 f) (δ : ℝ) (x : X)
    (hu : MapsTo (zoom x) disk (Ω : Set X)) (ha : degree a ≤ 2) :
    eLpNorm (derivative ⊤ a (fun y => θ y • scaled δ x f y)) 2 (vol ⊤) ≤
      derivativeConstant δ a * weightedNorm Ω 2 δ f := by
  have hs := local_scaled hf δ x
  have hz : ∀ y, 2 < ‖y‖ → θ y • scaled δ x f y = 0 := by
    intro y hy
    rw [unit_cutoff.2.2.2.2.2 y hy.le, zero_smul]
  have hm (b : Index) (hb : b ∈ subindices a) :
      AEStronglyMeasurable (fun y => coefficient a b y • derivative ⊤ b (scaled δ x f) y)
        (volume.restrict disk) :=
    (coefficient_continuous a b).aestronglyMeasurable.smul
      (hs.partial_local ((degree_mono (mem_subindices.mp hb)).trans ha) _
        (subset_univ _) disk_compact).1
  rw [(hs.mul_smooth unit_cutoff.1.contDiffOn).restrict_closedBall hz ha,
    eLpNorm_congr_ae (ae_restrict_of_ae (cutoff_terms hs ha)), derivativeConstant, Finset.sum_mul]
  refine (eLpNorm_sum_le hm (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum ?_)
  intro b hb
  have he : ∀ᵐ y ∂volume.restrict disk,
      ‖coefficient a b y • derivative ⊤ b (scaled δ x f) y‖ ≤
        coeffBound a b * ‖derivative ⊤ b (scaled δ x f) y‖ := by
    filter_upwards [ae_restrict_mem disk_compact.measurableSet] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (coeff_le _ _ hy) (norm_nonneg _)
  rw [mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans (mul_le_mul_right
    (scaled_bound hf δ x hu ((degree_mono (mem_subindices.mp hb)).trans ha)) _)

theorem cutoff_norm (hf : LocalSobolev ⊤ 2 f) (δ : ℝ) (x : X)
    (hu : MapsTo (zoom x) disk (Ω : Set X)) :
    unweightedNorm ⊤ 2 (fun y => θ y • scaled δ x f y) ≤
      jetCount 2 * (totalConstant δ * weightedNorm Ω 2 δ f) := by
  apply unweightedNorm_le_of_partials
  intro a
  refine (cutoff_bound hf δ x hu (mem_indices.mp a.property)).trans (mul_le_mul_left ?_ _)
  exact Finset.single_le_sum (f := fun b : JetIndex 2 => derivativeConstant δ b.val)
    (fun _ _ => zero_le) (Finset.mem_univ a)

end Multiply

end Pointwise

open Pointwise

def pointConstant (δ : ℝ) := C₂ * (jetCount 2 * totalConstant δ)

theorem pointConstant_lt_top (δ : ℝ) : pointConstant δ < ⊤ :=
  ENNReal.mul_lt_top C₂_lt_top (ENNReal.mul_lt_top (jetCount_lt_top _) (totalConstant_lt_top _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Region} {f : X → E} {δ : ℝ}

/-- The estimate for continuous representatives, localized in the original coordinates. -/
theorem LocalSobolev.pointwise_local (hf : LocalSobolev ⊤ 2 f) (hc : Continuous f)
    (δ : ℝ) (x : X) (hu : MapsTo (zoom x) disk (Ω : Set X)) :
    ‖powWeight (-δ) f x‖ₑ ≤ pointConstant δ * weightedNorm Ω 2 δ f := by
  have hm := (local_scaled hf δ x).compact_multiplier unit_cutoff.1
    (r := 2) (fun y hy => unit_cutoff.2.2.2.2.2 y hy.le)
  have hc' : Continuous (fun y => θ y • scaled δ x f y) :=
    unit_cutoff.1.continuous.smul (continuous_const.smul (hc.comp (show Continuous (zoom x) by
      unfold zoom
      fun_prop)))
  have hb := (hm.continuous_two_bound hc' 0).trans (mul_le_mul_right (cutoff_norm hf δ x hu) _)
  rw [unit_cutoff.2.2.2.2.1 0 (by simp), one_smul, scaled, zoom, smul_zero, add_zero] at hb
  simpa only [pointConstant, powWeight, mul_assoc] using hb

theorem MemWeighted.pointwise_bound (hf : MemWeighted ⊤ 2 δ f) (hc : Continuous f) (x : X) :
    ‖powWeight (-δ) f x‖ₑ ≤ pointConstant δ * weightedNorm ⊤ 2 δ f :=
  hf.1.pointwise_local hc δ x (fun _ _ => mem_univ _)

theorem MemWeighted.pointwise_ae (hf : MemWeighted ⊤ 2 δ f) :
    ∀ᵐ x ∂volume, ‖powWeight (-δ) f x‖ₑ ≤ pointConstant δ * weightedNorm ⊤ 2 δ f := by
  obtain ⟨g, ⟨hc, he⟩, _⟩ := hf.1.exists_continuous_two
  have he' : g =ᵐ[vol ⊤] f := ae_restrict_of_ae he
  have hg := hf.congr he'.symm
  filter_upwards [he] with x hx
  simpa only [powWeight, hx, hg.1.norm_congr he'] using hg.pointwise_bound hc x

theorem MemWeighted.pointwise_decay (hf : MemWeighted ⊤ 2 δ f) (hc : Continuous f) :
    Tendsto (fun ρ : ℝ => ⨆ x : X, ⨆ _ : ρ ≤ ‖x‖, ‖powWeight (-δ) f x‖ₑ)
      atTop (𝓝 0) := by
  have hd : Tendsto (fun ρ : ℝ => ρ / 4 - 2) atTop atTop :=
    tendsto_atTop_add_const_right _ (-2) (tendsto_id.atTop_div_const (by norm_num))
  have ht := ENNReal.Tendsto.const_mul (hf.tail_tendsto.comp hd)
    (Or.inr (pointConstant_lt_top δ).ne)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun ρ => iSup_le fun x => iSup_le fun hx =>
      hf.1.pointwise_local hc δ x (zoom_exterior x hx))

/-- The unique representative, its uniform weighted bound and its uniform tail limit. -/
theorem MemWeighted.pointwise (hf : MemWeighted ⊤ 2 δ f) :
    ∃! g : X → E, Continuous g ∧ g =ᵐ[volume] f ∧
      (⨆ x, ‖powWeight (-δ) g x‖ₑ) ≤ pointConstant δ * weightedNorm ⊤ 2 δ f ∧
      Tendsto (fun ρ : ℝ => ⨆ x : X, ⨆ _ : ρ ≤ ‖x‖, ‖powWeight (-δ) g x‖ₑ)
        atTop (𝓝 0) := by
  obtain ⟨g, ⟨hc, he⟩, hu⟩ := hf.1.exists_continuous_two
  have he' : g =ᵐ[vol ⊤] f := ae_restrict_of_ae he
  have hg := hf.congr he'.symm
  refine ⟨g, ⟨hc, he, ?_, hg.pointwise_decay hc⟩, fun h hh => hu h ⟨hh.1, hh.2.1⟩⟩
  rw [← hg.1.norm_congr he']
  exact iSup_le (hg.pointwise_bound hc)

end Curvature.Weighted
