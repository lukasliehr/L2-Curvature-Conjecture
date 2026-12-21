import Curvature.Graph.Background.Calculus
import Curvature.Sobolev.IntegralPlancherel
import Curvature.Sobolev.RealInteger
import Curvature.Hilbert.Conventions

/-!
# Integral bounds in graph labels

Items (10) and (26) of `st:graph-b:background`. The two inverse
Fourier isometries, their signs and the integral representation are
`Sobolev.plancherel`, `Sobolev.plancherel_extension` and
`Sobolev.integral_plancherel`. Use the real-space complexification
for the real version of the multiplier formula.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Graph.Background
open Sobolev

section Fourier

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem multiplier [InnerProductSpace ℂ E] [CompleteSpace E]
    {α : MultiIndex d} {f g : L2Class d E} (hd : HasWeakPartial ⊤ α f g) :
    (𝓕 g : L2Class d E) =ᵐ[volume] (fun ξ => multiSymbol α ξ • (𝓕 f : L2Class d E) ξ) :=
  (weakPartial_fourier α f g).mp hd

theorem real_multiplier [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {α : MultiIndex d} {f g : L2Class d E} (hd : HasWeakPartial ⊤ α f g) :
    (𝓕 (embedL2 g) : L2Class d (Complexified E)) =ᵐ[volume]
      (fun ξ => multiSymbol α ξ • (𝓕 (embedL2 f) : L2Class d (Complexified E)) ξ) :=
  (real_weakPartial_fourier α f g).mp hd

end Fourier

section Integral

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y}

theorem tonelli [SFinite ν] {b : X × Y → ℝ≥0∞} (hb : AEMeasurable b (μ.prod ν)) :
    (∫⁻ z, b z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, b (x,y) ∂ν ∂μ := lintegral_prod b hb

theorem tonelli_swap [SFinite μ] [SFinite ν] {b : X × Y → ℝ≥0∞}
    (hb : AEMeasurable b (μ.prod ν)) :
    (∫⁻ z, b z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, b (x,y) ∂μ ∂ν := lintegral_prod_symm b hb

variable {p q r : ℝ≥0∞}

theorem holder {u v : X → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (he : p⁻¹ + q⁻¹ = r⁻¹) : eLpNorm (u * v) r μ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  letI := (ENNReal.holderTriple_iff p q r).mpr he
  simpa only [smul_eq_mul] using! (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hv hu)

theorem holder_lengths {u : X → E} {v : X → F}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (he : p⁻¹ + q⁻¹ = r⁻¹) :
    eLpNorm (fun x => ‖u x‖ * ‖v x‖) r μ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  simpa only [eLpNorm_norm] using! holder hu.norm hv.norm he

theorem l2_of_bound {f : X → E} {C : ℝ} (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f 2 μ ≤ μ univ ^ (1 / 2 : ℝ) * ENNReal.ofReal C := by
  simpa only [ENNReal.toReal_ofNat,one_div] using eLpNorm_le_of_ae_bound (p := 2) h

end Integral

section Compact

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] {K : Set X}

theorem compact_continuity {f : X → E} (hk : IsCompact K) (hf : ContinuousOn f K) :
    UniformContinuousOn f K ∧ BddAbove ((fun x => ‖f x‖) '' K) :=
  ⟨hk.uniformContinuousOn_of_continuous hf,hk.bddAbove_image hf.norm⟩

theorem compact_extrema {f : X → ℝ} (hk : IsCompact K) (hne : K.Nonempty)
    (hf : ContinuousOn f K) :
    (∃ x ∈ K, IsMinOn f K x) ∧ (∃ x ∈ K, IsMaxOn f K x) :=
  ⟨hk.exists_isMinOn hne hf,hk.exists_isMaxOn hne hf⟩

theorem bounded_open {d : ℕ} {U : Set (Domain d)} {f : Domain d → E}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hf : ContinuousOn f (closure U)) :
    IsCompact (closure U) ∧ volume U < ⊤ ∧ MemLp f 2 (volume.restrict U) ∧
    eLpNorm f 2 (volume.restrict U) ≤ volume U ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (sSup ((fun x => ‖f x‖) '' U)) := by
  have hc := hb.isCompact_closure
  have hm := (hf.mono subset_closure).aestronglyMeasurable (μ := volume) ho.measurableSet
  have hv := (measure_mono (μ := volume) subset_closure).trans_lt hc.measure_lt_top
  have hd := hc.bddAbove_image hf.norm
  have hh : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ sSup ((fun y => ‖f y‖) '' U) :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx =>
      le_csSup (hd.mono (image_mono subset_closure)) (mem_image_of_mem _ hx)
  have he := l2_of_bound hh
  rw [Measure.restrict_apply_univ] at he
  exact ⟨hc,hv,⟨hm,he.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv.ne) ENNReal.ofReal_lt_top)⟩,he⟩

end Compact
end Curvature.Graph.Background
