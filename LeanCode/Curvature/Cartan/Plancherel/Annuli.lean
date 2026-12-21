import Curvature.Cartan.Plancherel
import Curvature.Analysis.DominatedNorm

/-!
# Annular interpretation of the radial profile

Lemma 122.14 (`st:cartan-wave:plancherel`), final paragraph. On
every good angular line the ordinary integral of each truncation
represents a class converging in L², without an L¹ hypothesis on
the full radial input.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Cartan.Plancherel
open Angular (Space Sphere σ)
open Atoms Atoms.Radial Fourier.ProductL2

def band (j : ℕ) := Icc ((2:ℝ)^j)⁻¹ ((2:ℝ)^j)

theorem eventually_mem_band {r : ℝ} (hr : 0 < r) : ∀ᶠ j in atTop, r ∈ band j := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop r⁻¹),
    ht.eventually (eventually_ge_atTop r)] with j h₁ h₂
  exact ⟨(inv_le_comm₀ (by positivity : 0 < (2:ℝ)^j) hr).mpr h₁,h₂⟩

def annular (f : Space → ℂ) (w : Sphere) (j : ℕ) : Line :=
  FourierScale.positive (slice volume (fun z : Sphere × ℝ =>
    (band j).indicator (fun r => raw f (z.1,r)) z.2) w)

variable {f : Space → ℂ} {w : Sphere}

theorem line_truncation (hm : MemLp (fun r => raw f (w,r)) 2 volume) :
    (∀ j, ⇑(annular f w j) =ᵐ[volume] (fun v =>
      ∫ r in band j, FourierScale.kernel r v * (r^3 • f (r • (w : Space))))) ∧
    Tendsto (annular f w) atTop (𝓝 (line f w)) := by
  let q := fun r => raw f (w,r)
  let u := fun j => (band j).indicator q
  have hb (j) : MeasurableSet (band j) := measurableSet_Icc
  have hu (j) : MemLp (u j) 2 volume := hm.indicator (hb j)
  have he (j) : annular f w j = FourierScale.positive ((hu j).toLp _) :=
    congrArg FourierScale.positive (slice_eq (f := fun z : Sphere × ℝ =>
      (band j).indicator (fun r => raw f (z.1,r)) z.2) (x := w) (hu j))
  constructor
  · intro j
    have hi : Integrable (u j) volume := by
      letI : IsFiniteMeasure (volume.restrict (band j)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      exact IntegrableOn.integrable_indicator ((hm.restrict (band j)).integrable (by norm_num)) (hb j)
    rw [he]
    refine (FourierScale.integral_rep hi (hu j)).2.2.trans (.of_forall fun v => ?_)
    dsimp only
    rw [FourierScale.ordinary, ← integral_indicator (hb j)]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ band j
    · have hp : 0 < r := lt_of_lt_of_le (by positivity : 0 < ((2:ℝ)^j)⁻¹) hr.1
      simp only [u,q,indicator_of_mem hr,raw,if_pos hp]
    · simp [u,hr]
  · have H : Tendsto (fun j => (hu j).toLp (u j)) atTop (𝓝 (hm.toLp _)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu q hm]
      let A := fun j => Ioi (0 : ℝ) \ band j
      have hz : ∀ᵐ r : ℝ, ∀ᶠ j in atTop, r ∉ A j := by
        filter_upwards with r
        by_cases hp : 0 < r
        · exact (eventually_mem_band hp).mono fun _ h h' => h'.2 h
        · exact .of_forall fun _ h => hp h.1
      have ht := (DominatedNorm.tails (l := atTop) (by norm_num) (by simp) hm
        (fun j => measurableSet_Ioi.diff (hb j)) hz).2.1
      refine ht.congr' (.of_forall fun j => ?_)
      have hsub : u j - q = -((A j).indicator q) := by
        funext r
        by_cases h : r ∈ band j
        · simp [u,A,h]
        · by_cases hp : 0 < r <;> simp [u,A,h,hp,q,raw]
      dsimp only
      rw [hsub,eLpNorm_neg]
    rw [line,slice_eq hm]
    exact ((FourierScale.positive.continuous.tendsto _).comp H).congr'
      (.of_forall fun n => (he n).symm)

def shell (j : ℕ) : Set Space := (fun ξ => ‖ξ‖) ⁻¹' band j

theorem shell_meas (j : ℕ) : MeasurableSet (shell j) :=
  measurableSet_Icc.preimage continuous_norm.measurable

/-- Truncating the weighted coefficient on concentric annuli gives the
joint L² limit with exactly the mass of the omitted frequencies. -/
theorem joint_truncation {z : Space → ℂ} (hz : MemLp z 2 volume) :
    let u := hz.toLp z
    let uj := fun j => (hz.indicator (shell_meas j)).toLp _
    Tendsto (fun j => profile (uj j)) atTop (𝓝 (profile u)) ∧
    ∀ j, ‖profile u - profile (uj j)‖ ^ 2 =
      2 * π * (∫⁻ ξ in (shell j)ᶜ, ‖z ξ‖ₑ ^ 2).toReal := by
  intro u uj
  have he (j) : ‖u - uj j‖ = (eLpNorm ((shell j)ᶜ.indicator z) 2 volume).toReal := by
    have hs : z - (shell j).indicator z = (shell j)ᶜ.indicator z := by
      funext ξ
      by_cases h : ξ ∈ shell j <;> simp [h]
    unfold u uj
    rw [← MemLp.toLp_sub,Lp.norm_toLp,hs]
  constructor
  · have hm : ∀ᵐ ξ ∂(volume : Measure Space), ∀ᶠ j in atTop, ξ ∉ (shell j)ᶜ :=
      (Measure.ae_ne volume (0 : Space)).mono fun _ hx =>
        (eventually_mem_band (norm_pos_iff.mpr hx)).mono fun _ hj => fun h => h hj
    have ht := (DominatedNorm.tails (l := atTop) (by norm_num) (by simp) hz
      (fun j => (shell_meas j).compl) hm).2.1
    have h : Tendsto uj atTop (𝓝 u) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).congr' (.of_forall fun j => ?_)
      dsimp only [Function.comp_apply]
      rw [dist_comm,dist_eq_norm,he]
    exact (profile.continuous.tendsto u).comp h
  · intro j
    rw [← map_sub,norm_profile,mul_pow,Real.sq_sqrt (by positivity),he,
      eLpNorm_indicator_eq_eLpNorm_restrict (shell_meas j).compl,← ENNReal.toReal_pow,slice_square]

end Curvature.Cartan.Plancherel
