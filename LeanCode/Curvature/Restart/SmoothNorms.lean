import Curvature.Restart.Norms
import Curvature.Harmonic.MetricChange.Basic
import Curvature.Weighted.Conventions

/-!
# Smooth arrays in coordinate norms

Lemma 133.13 (`st:fd204-2:smooth-norms`). The open domain may be
empty and the separate Lᵖ sizes may be infinite. In the Sobolev
estimate the multi-indices count each unordered partial once.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Restart
open Weighted (coordinate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E}

theorem D_weak (hf : ContDiffOn ℝ ∞ f Ω) (j : ℕ) (σ : Weighted.StringIndex j) :
    Sobolev.HasWeakDeriv volume Ω (Weighted.directions σ) f (fun x => D j f x σ) :=
  Harmonic.LimitNotation.classicalArray_weak (hf.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) le_rfl σ

theorem D_continuous (hf : ContDiffOn ℝ ∞ f Ω) (j : ℕ) : ContinuousOn (D j f) Ω := by
  apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 _)
  apply continuousOn_pi.mpr
  intro σ
  exact (Sobolev.directional_contDiffOn (k := 0) (vs := Weighted.directions σ) Ω.isOpen
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
      (by simp [Weighted.directions])).continuousOn

omit [NormedSpace ℝ E] in
theorem lp_sup (hf : ContinuousOn f Ω) : lp Ω f ⊤ = ⨆ x ∈ Ω, ‖f x‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun x hx => ?_)
  · rw [lp_top]
    exact essSup_le_of_ae_le _ ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      le_iSup₂_of_le x hx le_rfl)
  · by_cases h : lp Ω f ⊤ = ⊤
    · exact h.symm ▸ le_top
    have hh := Harmonic.continuous_bound Ω.isOpen hf ENNReal.toReal_nonneg
      (show lp Ω f ⊤ ≤ ENNReal.ofReal (lp Ω f ⊤).toReal from (ENNReal.ofReal_toReal h).symm.le) hx
    simpa only [ofReal_norm,ENNReal.ofReal_toReal h] using ENNReal.ofReal_le_ofReal hh

theorem D_sup (hf : ContDiffOn ℝ ∞ f Ω) (j : ℕ) :
    lp Ω (D j f) ⊤ = ⨆ x ∈ Ω, ‖D j f x‖ₑ := lp_sup (D_continuous hf j)

theorem coordinates_lp {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis ι ℝ V) {u : X → V} (hu : ContinuousOn u Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    lp Ω u p ≤ (∑ i, lp Ω (fun x => coordinate b i (u x)) p) ∧
    (∑ i, lp Ω (fun x => coordinate b i (u x)) p) ≤
      Module.finrank ℝ V * lp Ω u p := by
  let g (i : ι) (x : X) := ‖coordinate b i (u x)‖
  have hh (i : ι) (x : X) : ‖coordinate b i (u x)‖ ≤ ‖u x‖ :=
    (PiLp.norm_apply_le (b.repr (u x)) i).trans_eq (b.repr.norm_map _)
  have he (x : X) : ‖u x‖ ≤ (∑ i, g i) x := by
    rw [Finset.sum_apply]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [Weighted.coordinate_norm_sq b]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  have hm (i : ι) (_ : i ∈ Finset.univ) : AEStronglyMeasurable (g i) (vol Ω) :=
    (((coordinate b i).continuous.comp_continuousOn hu).norm).aestronglyMeasurable
      Ω.isOpen.measurableSet
  constructor
  · refine (eLpNorm_mono_real he).trans ((eLpNorm_sum_le hm hp).trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ => eLpNorm_norm _
  · refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      eLpNorm_mono (μ := vol Ω) (p := p) (f := fun x => coordinate b i (u x)) (g := u)
        (hh i))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Module.finrank_eq_card_basis b.toBasis]
    rfl

theorem ordinary_ordered [CompleteSpace E] (hf : ContDiffOn ℝ ∞ f Ω) (m : ℕ) :
    unweightedNorm Ω m f ^ 2 ≤ ∑ j : Fin (m+1), lp Ω (D j.val f) 2 ^ 2 := by
  have h := Weighted.classical_localSobolev
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  have hl := pow_le_pow_left₀ zero_le (Weighted.ordered_comparison h 0
    (b := fun _ => 1) measurable_const).1 2
  rw [Weighted.normAt,Weighted.orderedAt,one_div,← ENNReal.rpow_two,← ENNReal.rpow_two,
    ENNReal.rpow_inv_rpow two_ne_zero,ENNReal.rpow_inv_rpow two_ne_zero] at hl
  rw [Weighted.unweightedNorm_sq]
  refine le_trans (le_of_eq ?_) (hl.trans_eq ?_)
  · refine Finset.sum_congr rfl fun a _ => ?_
    change _ = eLpNorm (fun x => (1:ℝ) ^ Weighted.exponent 0 a.val •
      Weighted.derivative Ω a.val f x) 2 (vol Ω) ^ 2
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Real.one_rpow,one_smul,lp,eLpNorm_congr_ae (D_ae hf j.val)]

theorem smooth_norms [CompleteSpace E] (hf : ContDiffOn ℝ ∞ f Ω) (m : ℕ)
    {V : ℝ} (hV : 0 ≤ V) (hv : volume (Ω : Set X) ≤ ENNReal.ofReal V)
    {B : ℕ → ℝ} (hB : ∀ j ≤ m, 0 ≤ B j)
    (hb : ∀ j ≤ m, ∀ x ∈ Ω, ‖D j f x‖ ≤ B j) :
    unweightedNorm Ω m f ^ 2 ≤ ENNReal.ofReal (V * ∑ j ∈ Finset.range (m+1), B j ^ 2) := by
  rw [ENNReal.ofReal_mul hV,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  refine (ordinary_ordered hf m).trans (Finset.sum_le_sum fun j _ => ?_)
  have h : ∀ᵐ x ∂vol Ω, ‖D j.val f x‖ₑ ≤ ENNReal.ofReal (B j.val) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb j.val (by omega) x hx)
  rw [lp,Weighted.eLpNorm_two_sq,mul_comm (ENNReal.ofReal V)]
  refine le_trans (lintegral_mono_ae (h.mono fun _ hx =>
    pow_le_pow_left₀ zero_le hx 2)) ?_
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_pow (hB j.val (by omega))]
  exact mul_le_mul_right hv _

end Curvature.Restart
