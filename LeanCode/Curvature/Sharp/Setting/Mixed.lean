import Curvature.Sharp.Setting.Basic
import Curvature.Fourier.ProductL2
import Curvature.Cartan.MixedNorms.Measurable

/-!
# Measurable mixed norms and time slices on the plane

Definition 23.1 (3) and (4). In either order even the inner
essential supremum is measurable. All norm identities are in
the extended nonnegative reals. Only the passage to Bochner
classes requires finiteness.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)
open Fourier.ProductL2 (slice slice_square)

variable {E : Type*} [NormedAddCommGroup E]

theorem measurable_inner {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure B) [SFinite ν] {f : A × B → E} (hf : StronglyMeasurable f) (p : ℝ≥0∞) :
    Measurable (fun x => eLpNorm (fun y => f (x,y)) p ν) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases ht : p = ⊤
  · subst p
    refine measurable_of_Ioi fun r => ?_
    have h : MeasurableSet {z | r < ‖f z‖ₑ} := measurableSet_lt measurable_const hf.enorm
    have he : (fun x => eLpNorm (fun y => f (x,y)) ⊤ ν) ⁻¹' Ioi r =
        {x | 0 < ν (Prod.mk x ⁻¹' {z | r < ‖f z‖ₑ})} :=
      Set.ext fun x => Cartan.Mixed.upper_ray ν (fun y => ‖f (x,y)‖ₑ) r
    rw [he]
    exact measurableSet_lt measurable_const (measurable_measure_prodMk_left h)
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht]
  exact ((hf.enorm.pow_const _).lintegral_prod_right').pow_const _

variable {T : ℝ} {u v : ℝ × X → E}

theorem measurable_tx (hu : StronglyMeasurable u) (p : ℝ≥0∞) :
    Measurable (fun t => eLpNorm (fun x => u (t,x)) p volume) :=
  measurable_inner volume hu p

theorem measurable_xt (T : ℝ) (hu : StronglyMeasurable u) (q : ℝ≥0∞) :
    Measurable (fun x => eLpNorm (fun t => u (t,x)) q (time T)) :=
  measurable_inner (time T) (hu.comp_measurable measurable_swap) q

theorem tx_congr (q p : ℝ≥0∞) (he : u =ᵐ[slab T] v) :
    tx T q p u = tx T q p v :=
  eLpNorm_congr_ae ((Measure.ae_ae_eq_curry_of_prod he).mono fun _ h => eLpNorm_congr_ae h)

theorem xt_congr (p q : ℝ≥0∞) (he : u =ᵐ[slab T] v) :
    xt T p q u = xt T p q v := by
  have hh : u ∘ Prod.swap =ᵐ[volume.prod (time T)] v ∘ Prod.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp he
  exact eLpNorm_congr_ae ((Measure.ae_ae_eq_curry_of_prod hh).mono fun _ h => eLpNorm_congr_ae h)

theorem Q_congr (he : u =ᵐ[slab T] v) : Q T u = Q T v := xt_congr _ _ he

private theorem extended_square {A : Type*} [MeasurableSpace A] (η : Measure A)
    (g : A → ℝ≥0∞) : eLpNorm g 2 η ^ 2 = ∫⁻ x, g x ^ 2 ∂η := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [enorm_eq_self,ENNReal.toReal_ofNat,ENNReal.rpow_two,one_div]
  rw [← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem tx_two (hu : AEStronglyMeasurable u (slab T)) :
    tx T 2 2 u = eLpNorm u 2 (slab T) := by
  apply ENNReal.rpow_left_injective (show (2:ℝ) ≠ 0 by norm_num)
  simp only [ENNReal.rpow_two,tx,extended_square,slice_square]
  exact (lintegral_prod _ (hu.enorm.pow_const (2:ℕ))).symm

theorem xt_two (hu : AEStronglyMeasurable u (slab T)) :
    xt T 2 2 u = eLpNorm u 2 (slab T) := by
  apply ENNReal.rpow_left_injective (show (2:ℝ) ≠ 0 by norm_num)
  simp only [ENNReal.rpow_two,xt,extended_square,slice_square]
  exact (lintegral_prod_symm _ (hu.enorm.pow_const (2:ℕ))).symm

theorem Q_eq (T : ℝ) (u : ℝ × X → E) :
    Q T u = essSup (fun x => (∫⁻ t, ‖u (t,x)‖ₑ ^ 2 ∂time T) ^ (1/2:ℝ)) volume := by
  simp only [Q,xt,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,enorm_eq_self,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,ENNReal.rpow_two]

theorem inner_finite {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ≥0∞}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : Measurable f) (h : eLpNorm f q μ < ⊤) :
    ∀ᵐ x ∂μ, f x < ⊤ := by
  by_cases hq' : q = ⊤
  · subst q
    filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
    rw [enorm_eq_self] at hx
    exact hx.trans_lt h
  have hp := zero_lt_one.trans_le hq
  have he := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp.ne' hq').mp h
  simp only [enorm_eq_self] at he
  filter_upwards [ae_lt_top (hf.pow_const q.toReal) he.ne] with x hx
  by_contra! htop
  exact hx.ne (ENNReal.rpow_eq_top_iff.mpr
    (.inr ⟨top_unique htop,ENNReal.toReal_pos hp.ne' hq'⟩))

variable [TopologicalSpace.SeparableSpace E]

theorem tx_two_slice {q : ℝ≥0∞} (hq : 1 ≤ q) (hu : StronglyMeasurable u)
    (h : tx T q 2 u < ⊤) :
    MemLp (slice volume u) q (time T) ∧
    eLpNorm (slice volume u) q (time T) = tx T q 2 u ∧
    ∀ᵐ t ∂time T, MemLp (fun x => u (t,x)) 2 volume ∧
      ⇑(slice volume u t) =ᵐ[volume] fun x => u (t,x) := by
  letI := (Fourier.separable_euclidean_L2 2 ℝ).1
  have hm := Fourier.ProductL2.stronglyMeasurable_slice volume hu
  have he : ∀ᵐ t ∂time T, MemLp (fun x => u (t,x)) 2 volume := by
    filter_upwards [inner_finite hq (measurable_tx hu 2) h] with t ht
    exact ⟨(hu.comp_measurable measurable_prodMk_left).aestronglyMeasurable,ht⟩
  have hn : eLpNorm (slice volume u) q (time T) = tx T q 2 u := by
    refine eLpNorm_congr_enorm_ae (he.mono fun t ht => ?_)
    rw [Fourier.ProductL2.slice_eq ht,Lp.enorm_toLp,enorm_eq_self]
  exact ⟨⟨hm.aestronglyMeasurable,hn.trans_lt h⟩,hn,
    he.mono fun _ ht => ⟨ht,Fourier.ProductL2.coe_slice ht⟩⟩

end Curvature.Sharp
