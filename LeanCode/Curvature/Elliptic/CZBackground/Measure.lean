import Curvature.Elliptic.Background.Integration
import Curvature.Measure.PowerBounds
import Curvature.Measure.ExtendedHolder
import Curvature.Measure.BallVolume
import Curvature.Measure.TestConvolution

/-!
# Measures and convergence in the Calderón–Zygmund background

Part 3, Remark 11.1 (`st:cz-a:background`). The order of integration
in the first Tonelli assertion requires s-finiteness of just the inner
factor. Completion retains all set values, including those of sets
outside the original measurable space.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Curvature.Elliptic.CZ

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem tonelli_right [SFinite ν] {h : X × Y → ℝ≥0∞}
    (hh : AEMeasurable h (μ.prod ν)) :
    (∫⁻ z, h z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ) ∧
    (Measurable h → Measurable (fun x ↦ ∫⁻ y, h (x,y) ∂ν)) :=
  ⟨lintegral_prod _ hh, fun hm ↦ hm.lintegral_prod_right'⟩

theorem tonelli_left [SFinite μ] {h : X × Y → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun y ↦ ∫⁻ x, h (x,y) ∂μ) :=
  hh.lintegral_prod_left'

theorem monotone_integral {h : ℕ → X → ℝ≥0∞} (hm : ∀ n, Measurable (h n))
    (hi : ∀ n, h n ≤ᵐ[μ] h (n+1)) :
    (∫⁻ x, ⨆ n, h n x ∂μ) = ⨆ n, ∫⁻ x, h n x ∂μ :=
  lintegral_iSup_ae hm hi

theorem dominated_nonnegative {h : ℕ → X → ℝ≥0∞} {H f : X → ℝ≥0∞}
    (hm : ∀ n, Measurable (h n)) (hb : ∀ n, h n ≤ᵐ[μ] H)
    (hi : (∫⁻ x, H x ∂μ) < ⊤)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫⁻ x, h n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) :=
  tendsto_lintegral_of_dominated_convergence H hm hb hi.ne hf

theorem set_limits (μ : Measure X) (A : ℕ → Set X) :
    (Monotone A → μ (⋃ n, A n) = ⨆ n, μ (A n)) ∧
    (Antitone A → (∀ n, NullMeasurableSet (A n) μ) → (∃ n, μ (A n) < ⊤) →
      μ (⋂ n, A n) = ⨅ n, μ (A n)) ∧
    (Pairwise (fun i j ↦ Disjoint (A i) (A j)) → (∀ n, MeasurableSet (A n)) →
      μ (⋃ n, A n) = ∑' n, μ (A n)) ∧
    ((∀ n, μ (A n) = 0) → μ (⋃ n, A n) = 0) :=
  ⟨fun h ↦ h.measure_iUnion, fun h hm ⟨n, hn⟩ ↦ h.measure_iInter hm ⟨n, hn.ne⟩,
    fun h hm ↦ measure_iUnion h hm, measure_iUnion_null⟩

theorem cauchy_schwarz {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ≤
      (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have he := extended_norm_product hf hg (p := 2) (q := 2) (r := 1)
    (by rw [inv_one]; exact ENNReal.inv_two_add_inv_two)
  simpa only [eLpNorm_one_eq_lintegral_enorm, enorm_eq_self, Pi.mul_apply,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by simp : (2:ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat, ENNReal.rpow_two] using he

theorem threshold_length [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ)
    {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    μ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal (t ^ (-q)) *
      eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  have he := (power_threshold hf.enorm ht hq).2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le, one_div, ENNReal.rpow_inv_rpow hq.ne']
  exact he

theorem lp_formula [NormedAddCommGroup E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : Lp E p μ) :
    CompleteSpace (Lp E p μ) ∧ AEStronglyMeasurable v μ ∧
    eLpNorm v p μ < ⊤ ∧ ‖v‖ = (eLpNorm v p μ).toReal ∧
    (p < ⊤ → eLpNorm v p μ = (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1/p.toReal)) ∧
    (p = ⊤ → eLpNorm v p μ = essSup (fun x ↦ ‖v x‖ₑ) μ) :=
  ⟨inferInstance, (Lp.memLp v).1, (Lp.memLp v).2, Lp.norm_def _,
    fun hp ↦ eLpNorm_eq_lintegral_rpow_enorm_toReal
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp.ne, fun hp ↦ by subst p; rfl⟩

theorem in_measure_subsequence [PseudoEMetricSpace E] {u : ℕ → X → E} {f : X → E}
    (hu : TendstoInMeasure μ u atTop f) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ u (n k) x) atTop (𝓝 (f x)) :=
  hu.exists_seq_tendsto_ae

theorem in_measure_unique [EMetricSpace E] {u : ℕ → X → E} {f g : X → E}
    (hf : TendstoInMeasure μ u atTop f) (hg : TendstoInMeasure μ u atTop g) :
    f =ᵐ[μ] g :=
  tendstoInMeasure_ae_unique hf hg

theorem completion (μ : Measure X) (A : Set X) :
    μ.completion A = μ A ∧ ae μ.completion = ae μ ∧
    (MeasurableSet (α := NullMeasurableSpace X μ) A ↔ NullMeasurableSet A μ) ∧
    (μ A = 0 → ∃ B, A ⊆ B ∧ MeasurableSet B ∧ μ B = 0) :=
  ⟨μ.completion_apply A, μ.ae_completion, Iff.rfl, exists_measurable_superset_of_null⟩

theorem measurable_bounds {A : Set X} (h : NullMeasurableSet A μ) :
    ∃ B C, B ⊆ A ∧ A ⊆ C ∧ MeasurableSet B ∧ MeasurableSet C ∧ B =ᵐ[μ] A ∧
      C =ᵐ[μ] A ∧ μ B = μ A ∧ μ C = μ A := by
  obtain ⟨B,hB,hb,hb'⟩ := h.exists_measurable_subset_ae_eq
  obtain ⟨C,hC,hc,hc'⟩ := h.exists_measurable_superset_ae_eq
  exact ⟨B,C,hB,hC,hb,hc,hb',hc',measure_congr hb',measure_congr hc'⟩

theorem countably_generated [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] :
    MeasurableSpace.CountablyGenerated Y :=
  BorelSpace.countablyGenerated

theorem original_version [MeasurableSpace.CountablyGenerated Y] {f : X → Y}
    (h : ∀ s : Set Y, MeasurableSet s → NullMeasurableSet (f ⁻¹' s) μ) :
    AEMeasurable f μ ∧ ∃ g, Measurable g ∧ f =ᵐ[μ] g := by
  have ha := (show NullMeasurable f μ from fun _ hs ↦ h _ hs).aemeasurable
  exact ⟨ha, ha.mk f, ha.measurable_mk, ha.ae_eq_mk⟩

end Curvature.Elliptic.CZ
