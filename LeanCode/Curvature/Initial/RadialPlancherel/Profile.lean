import Curvature.Initial.RadialPlancherel.Data

/-!
# A joint Borel representative of the radial transform

Lemma 30.16, `st:coarea:radial-plancherel` (ii). The joint function is
zero exactly by convention on the union of the two infinite-section
sets. On its complement we use the continuous positive-exponent
integral representative at every real argument.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.RadialPlancherel
open Angular (Sphere Space σ)
open Atoms.FourierScale (kernel)
open Coarea.Polar (radial)

open scoped Classical in
def profile (m : Multiplier) (h : Space → ℂ) (w : Sphere) (s : ℝ) :=
  if w ∈ Z m h then 0 else line (φ m h w) s

variable {m : Multiplier} {h : Space → ℂ} {w : Sphere}

theorem profile_zero (hw : w ∈ Z m h) (s : ℝ) : profile m h w s = 0 := if_pos hw

theorem profile_apply (hw : w ∉ Z m h) (s : ℝ) :
    profile m h w s = ∫ r, kernel r s * φ m h w r ∂radial := if_neg hw

namespace Data
variable (d : Data m h)
include d

theorem slice_measurable (w : Sphere) : Measurable (φ m h w) :=
  d.φ_measurable.comp ((show Measurable (fun _ : ℝ => w) from measurable_const).prodMk measurable_id)

theorem slice (hw : w ∉ Z m h) :
    Integrable (φ m h w) radial ∧ MemLp (φ m h w) 2 radial := by
  have hh : mass m h w ≠ ⊤ ∧ energy m h w ≠ ⊤ := not_or.mp hw
  exact ⟨⟨(d.slice_measurable w).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (lt_top_iff_ne_top.mpr hh.1)⟩,
    (mem_two (d.slice_measurable w)).mpr (lt_top_iff_ne_top.mpr hh.2)⟩

theorem measurable : Measurable (fun z : ℝ × Sphere => profile m h z.2 z.1) := by
  have hc : Continuous (fun z : (ℝ × Sphere) × ℝ => kernel z.2 z.1.1) := by
    unfold kernel
    fun_prop
  have hm : Measurable (fun z : (ℝ × Sphere) × ℝ => φ m h z.1.2 z.2) :=
    d.φ_measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite (d.exceptional.1.preimage measurable_snd) measurable_const
    ((hc.measurable.mul hm).stronglyMeasurable.integral_prod_right' (ν := radial)).measurable

theorem continuous (w : Sphere) : Continuous (profile m h w) := by
  by_cases hw : w ∈ Z m h
  · rw [show profile m h w = fun _ => 0 from funext (profile_zero hw)]
    exact continuous_const
  rw [show profile m h w = line (φ m h w) from funext (profile_apply hw)]
  exact (line_plancherel (d.slice hw).1 (d.slice hw).2).1

theorem energy_profile (hw : w ∉ Z m h) :
    (∫⁻ s, ‖profile m h w s‖ₑ ^ 2) = ENNReal.ofReal (2*π) * energy m h w := by
  rw [show profile m h w = line (φ m h w) from funext (profile_apply hw)]
  exact (line_plancherel (d.slice hw).1 (d.slice hw).2).2

theorem profile_mem (w : Sphere) : MemLp (profile m h w) 2 volume := by
  by_cases hw : w ∈ Z m h
  · rw [show profile m h w = (0 : ℝ → ℂ) from funext (profile_zero hw)]
    exact MemLp.zero
  rw [mem_two (d.continuous w).measurable,d.energy_profile hw]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (not_or.mp hw).2)

theorem square_measurable :
    Measurable (fun w => ∫⁻ s, ‖profile m h w s‖ₑ ^ 2) :=
  (d.measurable.enorm.pow_const (2:ℕ)).lintegral_prod_left'

theorem identity :
    (∫⁻ w, ∫⁻ s, ‖profile m h w s‖ₑ ^ 2 ∂volume ∂σ) =
      ENNReal.ofReal (2*π) * ∫⁻ ξ, ‖weighted m h ξ‖ₑ ^ 2 := by
  rw [← d.energy_total,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae (d.good.mono fun _ hw => d.energy_profile hw)

theorem radial_plancherel :
    (∫⁻ w, ∫⁻ s, ‖profile m h w s‖ₑ ^ 2 ∂volume ∂σ) =
      ENNReal.ofReal (2*π) * ∫⁻ ξ, ‖extend m ‖ξ‖‖ₑ ^ 2 * ‖ξ‖ₑ ^ 2 * ‖h ξ‖ₑ ^ 2 := by
  rw [d.identity]
  simp_rw [second_size]

end Data

theorem profile_bound (m : Multiplier) (h : Space → ℂ) (w : Sphere) (s : ℝ) :
    ‖profile m h w s‖ ≤ ∫ r, ‖φ m h w r‖ ∂radial := by
  by_cases hw : w ∈ Z m h
  · rw [profile_zero hw,norm_zero]
    exact integral_nonneg fun _ => norm_nonneg _
  rw [profile_apply hw]
  exact line_bound _ _

end Curvature.Initial.RadialPlancherel
