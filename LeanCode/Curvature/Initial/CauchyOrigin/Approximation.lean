import Curvature.Initial.CauchyOrigin.Bounded
import Curvature.Analysis.DominatedNorm

/-!
# Annular cutoff at the origin

Use the cutoff at 1/(n+1) on the coefficient itself. Multiplication
by the joint weight commutes with the cutoff, so a single L² tail
estimate gives simultaneous convergence in both weighted norms.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Differentiate (radial)
open CauchyRows (joint value power)

def removed (n : ℕ) := {ξ : Space | ‖ξ‖ < ((n:ℝ)+1)⁻¹}

theorem removed_measurable (n : ℕ) : MeasurableSet (removed n) :=
  measurableSet_lt measurable_norm measurable_const

theorem removed_eventually : ∀ᵐ ξ ∂volume, ∀ᶠ n in atTop, ξ ∉ removed n := by
  filter_upwards [Measure.ae_ne volume (0:Space)] with ξ h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ξ‖⁻¹)] with n hn
  change ¬ ‖ξ‖ < ((n:ℝ)+1)⁻¹
  exact not_lt.mpr ((inv_le_comm₀ (by positivity) (norm_pos_iff.mpr h)).mpr
    (hn.trans (le_add_of_nonneg_right zero_le_one)))

def cut (n : ℕ) (g : Space → ℂ) := (removed n)ᶜ.indicator g

theorem cut_mem {g : Space → ℂ} (hm : Measurable g) (hh : MemLp (radial g) 2 volume)
    (n : ℕ) : MemLp (cut n g) 2 volume := by
  refine hh.of_le_mul (c := (n:ℝ)+1) (hm.indicator (removed_measurable n).compl).aestronglyMeasurable
    (.of_forall fun ξ => ?_)
  by_cases hx : ξ ∈ (removed n)ᶜ
  · have hb : ((n:ℝ)+1)⁻¹ ≤ ‖ξ‖ := le_of_not_gt hx
    rw [cut,indicator_of_mem hx,radial,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by
      rw [← div_le_iff₀ (show (0:ℝ) < ‖ξ‖ from lt_of_lt_of_le (by positivity) hb)]
      rw [one_div]
      exact (inv_le_comm₀ (lt_of_lt_of_le (by positivity) hb) (by positivity)).mpr hb)
  rw [cut,indicator_of_notMem hx,norm_zero]
  positivity

variable {R : ℝ} {f : X} (hf : Bounded R f)

def entry (i : Fin 2) (n : ℕ) : Inversion.Dstar :=
  let g := coefficient R f i
  let hm := cut_mem (coefficient_measurable R f i) (hf.radial_mem i) n
  let r := ((n:ℝ)+1)⁻¹
  let B : Inversion.Band := ⟨r,max r R,by unfold r; positivity,le_max_left ..⟩
  ⟨hm.toLp (cut n g),B,by
    filter_upwards [hm.coeFn_toLp] with ξ he hx
    rw [he]
    by_cases hz : ξ ∈ (removed n)ᶜ
    · have ha : r ≤ ‖ξ‖ := le_of_not_gt hz
      have hb : R < ‖ξ‖ := lt_of_not_ge (fun hu => hx ⟨ha,hu.trans (le_max_right ..)⟩)
      rw [cut,indicator_of_mem hz]
      exact coefficient_off _ _ _ hb
    exact indicator_of_notMem hz _⟩

def sequence (n : ℕ) : Inputs := (entry hf 0 n,entry hf 1 n)

theorem entry_ae (i : Fin 2) (n : ℕ) : ⇑(entry hf i n).val =ᵐ[volume] cut n (coefficient R f i) :=
  (cut_mem (coefficient_measurable R f i) (hf.radial_mem i) n).coeFn_toLp

theorem sequence_ae (i : Fin 2) (n : ℕ) :
    rep (annular (sequence hf n)) i =ᵐ[volume] cut n (coefficient R f i) := by
  refine (CauchyRows.annular_rep _ _).trans ?_
  fin_cases i
  · exact entry_ae hf 0 n
  exact entry_ae hf 1 n

theorem cut_tendsto {g : ℕ → FIO.Scalar} {u : FIO.Scalar}
    (h : ∀ n, ⇑(g n) =ᵐ[volume] cut n u) : Tendsto g atTop (𝓝 u) := by
  have ht := (DominatedNorm.tails (l := atTop) (by norm_num) (by simp)
    (Lp.memLp u) removed_measurable removed_eventually).2.1
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => eLpNorm_mono_ae ?_
  filter_upwards [h n] with ξ he
  rw [Pi.sub_apply,he]
  by_cases hx : ξ ∈ removed n <;> simp [cut,hx]

theorem convergence₂ {u : X₂} (hu : value u = f) :
    Tendsto (fun n => annular₂ (sequence hf n)) atTop (𝓝 u) := by
  have ht (i : Fin 2) : Tendsto (fun n => joint (annular₂ (sequence hf n)) i) atTop (𝓝 (joint u i)) := by
    refine cut_tendsto fun n => ?_
    have he := CauchyRows.joint_formula (annular₂ (sequence hf n)) i
    rw [CauchyRows.value_annular] at he
    have hc := CauchyRows.joint_formula u i
    rw [hu] at hc
    filter_upwards [he,hc,sequence_ae hf i n,hf.ae i] with ξ h₁ h₂ h₃ h₄
    rw [h₁,h₃]
    by_cases hx : ξ ∈ removed n <;> simp [cut,hx,h₂,h₄]
  have hi : Tendsto (fun n => joint (annular₂ (sequence hf n))) atTop (𝓝 (joint u)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr ht)
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    (joint.symm.continuous.tendsto _).comp hi

theorem convergence :
    Tendsto (fun n => annular (sequence hf n)) atTop (𝓝 f) := by
  obtain ⟨u,hu⟩ := hf.order
  simpa only [Function.comp_def,CauchyRows.value_annular,hu] using
    (value.continuous.tendsto u).comp (convergence₂ hf hu)

theorem simultaneous :
    ∃ u : X₂, value u = f ∧
      Tendsto (fun n => annular (sequence hf n)) atTop (𝓝 f) ∧
      Tendsto (fun n => power (annular₂ (sequence hf n))) atTop (𝓝 (power u)) := by
  obtain ⟨u,hu⟩ := hf.order
  exact ⟨u,hu,convergence hf,(power.continuous.tendsto u).comp (convergence₂ hf hu)⟩

end Curvature.Initial.CauchyOrigin
