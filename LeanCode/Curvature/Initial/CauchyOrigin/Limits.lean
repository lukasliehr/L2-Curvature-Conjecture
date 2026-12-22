import Curvature.Initial.CauchyOrigin.Formula
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identification of the energy representatives

Convergence in the energy topology gives convergence of the
position in L⁶ and the velocity in L², hence also local L¹
convergence. A subsequence converging almost everywhere identifies
the representatives with the limits of the annular integrals.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open scoped Sobolev.Homogeneous
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sobolev.Homogeneous (DotH1 equivalence J)
open CauchyRows (cauchy)

theorem position_continuous : Continuous (fun z : Energy => z.fst.value) := by
  have he : (fun z : Energy => z.fst.value) =
      fun z => J ℂ ((equivalence ℂ ℂ).symm z.fst) :=
    funext fun _ => (DotH1.value_toCompletion _).symm
  rw [he]
  exact (J ℂ).continuous.comp ((equivalence ℂ ℂ).symm.continuous.comp
    (WithLp.fstL 1 ℂ FIO.Homogeneous.Dot FIO.Scalar).continuous)

theorem velocity_continuous : Continuous (fun z : Energy => z.snd) :=
  (WithLp.sndL 1 ℂ FIO.Homogeneous.Dot FIO.Scalar).continuous

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : Lp ℂ p (volume : Measure Space)}
    {v : ℕ → Lp ℂ p (volume : Measure Space)} {F : ℕ → Space → ℂ} {f : Space → ℂ}

theorem identify (hv : Tendsto v atTop (𝓝 u)) (he : ∀ n, ⇑(v n) =ᵐ[volume] F n)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ⇑u =ᵐ[volume] f := by
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr he] with x hx hx'
  refine tendsto_nhds_unique hx ?_
  exact ((ht x).comp hφ.tendsto_atTop).congr' (.of_forall fun n => (hx' (φ n)).symm)

theorem local_L1 (hv : Tendsto v atTop (𝓝 u)) (he : ∀ n, ⇑(v n) =ᵐ[volume] F n)
    {K : Set Space} (hk : volume K < ⊤) :
    Tendsto (fun n => eLpNorm (F n - ⇑u) 1 (volume.restrict K)) atTop (𝓝 0) := by
  let μ := (volume : Measure Space).restrict K
  let C := μ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / p.toReal)
  have hp : 1 ≤ p := Fact.out
  have ht : C ≠ ⊤ := by
    unfold C μ
    rw [Measure.restrict_apply_univ,ENNReal.toReal_one,div_one]
    apply (ENNReal.rpow_lt_top_of_nonneg _ hk.ne).ne
    rw [sub_nonneg,one_div]
    rcases eq_or_ne p ⊤ with rfl|hs
    · simp
    exact inv_le_one_of_one_le₀ (by rwa [← ENNReal.toReal_one,ENNReal.toReal_le_toReal
      ENNReal.one_ne_top hs])
  have hd := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hv
  have hl := (ENNReal.continuous_mul_const ht).continuousAt.tendsto.comp hd
  rw [zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) fun n => ?_
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
    (((Lp.aestronglyMeasurable (v n)).sub (Lp.aestronglyMeasurable u)).restrict (s := K))
  rw [eLpNorm_congr_ae (ae_restrict_of_ae ((he n).symm.sub (.refl _ _)))]
  exact hi.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) C)

variable {R : ℝ} {a : X} (U : X →L[ℂ] Energy) (ha : Bounded R a)

theorem energy_position :
    Tendsto (fun n => (U (annular (sequence ha n))).fst.value) atTop (𝓝 (U a).fst.value) :=
  (position_continuous.comp U.continuous).continuousAt.tendsto.comp (convergence ha)

theorem energy_velocity :
    Tendsto (fun n => (U (annular (sequence ha n))).snd) atTop (𝓝 (U a).snd) :=
  (velocity_continuous.comp U.continuous).continuousAt.tendsto.comp (convergence ha)

variable {g gbar : Field} {q : Seed} {R₀ : ℝ} (D : Inversion.Data g gbar q R₀)
    (hU : Agrees D U)
include hU

theorem local_position {K : Set Space} (hk : volume K < ⊤) :
    Tendsto (fun n => eLpNorm ((cauchy D (sequence ha n)).1 - ⇑(U a).fst.value) 1
      (volume.restrict K)) atTop (𝓝 0) :=
  local_L1 (energy_position U ha) (fun n => (hU (sequence ha n)).1) hk

theorem local_velocity {K : Set Space} (hk : volume K < ⊤) :
    Tendsto (fun n => eLpNorm ((cauchy D (sequence ha n)).2 - ⇑(U a).snd) 1
      (volume.restrict K)) atTop (𝓝 0) :=
  local_L1 (energy_velocity U ha) (fun n => (hU (sequence ha n)).2) hk

end Curvature.Initial.CauchyOrigin
