import Curvature.Exterior.RoundJets
import Curvature.Exterior.ScaledPhase.Basic
import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Physical mixed derivatives from chart bounds

Step 3 of `st:a16-exterior:phase`. The round covariant derivative
acts only on angular slots. Rescaling the spatial coordinate therefore
introduces exactly one factor of the radius per Cartesian derivative.
-/

open Metric Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Sphere Space)
open Initial.CapArea (Frame)
open RoundJets (W Index omega U pullback joint mixed length)
open Optical.JetProducts (jet)
open Weighted (degree)
open Sobolev (MultiIndex)

set_option synthInstance.maxSize 3072

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space × Sphere → E} {R A : ℝ} {Y x : Space} {p : Sphere}
    {γ : MultiIndex 3} {j m : ℕ}

def scaled (R : ℝ) (F : Space × Sphere → E) (w : Space × Sphere) := F (R • w.1,w.2)

theorem scaled_smooth (hf : ContMDiff I 𝓘(ℝ,E) ∞ F) (R : ℝ) :
    ContMDiff I 𝓘(ℝ,E) ∞ (scaled R F) := by
  let L : Space →L[ℝ] Space := R • ContinuousLinearMap.id ℝ Space
  exact hf.comp ((L.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Take the angular jets before the spatial derivative. At fixed
direction this gives a smooth function on all of Cartesian space. -/
theorem joint_slice (hf : ContMDiff I 𝓘(ℝ,E) ∞ F) (j : ℕ) (p : Sphere) :
    ContDiff ℝ ∞ (fun y => joint F j (y,p.val)) := by
  have hl := RoundJets.lift_smooth (O := univ) hf.contMDiffOn
  have hj := RoundJets.joint_smooth (isOpen_univ.prod isClosed_singleton.isOpen_compl) hl j
  exact contDiffOn_univ.mp (hj.comp (contDiffOn_id.prodMk contDiffOn_const)
    fun _ _ => ⟨mem_univ _,ne_zero_of_mem_unit_sphere p⟩)

theorem mixed_scaled (hf : ContMDiff I 𝓘(ℝ,E) ∞ F) (hR : 0 < R)
    (γ : MultiIndex 3) (j : ℕ) (Y : Space) (p : Sphere) :
    mixed (scaled R F) γ j Y p = R^degree γ • mixed F γ j (R • Y) p :=
  Extension.Classical.Final.partial_rescale (joint_slice hf j p) hR γ Y

theorem length_scaled (hf : ContMDiff I 𝓘(ℝ,E) ∞ F) (hR : 0 < R)
    (γ : MultiIndex 3) (j : ℕ) (Y : Space) (b : Frame p) :
    length b (mixed (scaled R F) γ j Y p) = R^degree γ * length b (mixed F γ j (R • Y) p) := by
  rw [mixed_scaled hf hR,length,length]
  simp only [smul_apply,norm_smul,Real.norm_of_nonneg (pow_nonneg hR.le _),
    mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hR.le _)]

def roundCost (m : ℕ) := (RoundJets.estimate m).choose

theorem roundCost_pos (m : ℕ) : 0 < roundCost m := (RoundJets.estimate m).choose_spec.1

/-- Only the chart bounds at the given direction and spatial point enter.
The output frame is arbitrary and the constant is independent of it. -/
theorem transfer (hf : ContMDiff I 𝓘(ℝ,E) ∞ F) (hR : 0 < R) (hY : Y ∈ ScaledPhase.B)
    (hγ : degree γ + j ≤ m)
    (hj : ∀ c : Index, ∀ z ∈ U, omega c z = p →
      jet m (pullback c (scaled R F)) (WithLp.toLp 2 (Y,z)) ≤ A)
    (b : Frame p) :
    length b (mixed F γ j (R • Y) p) ≤ roundCost m * A / R^degree γ := by
  obtain ⟨c,z,hz,rfl⟩ := RoundJets.cover p
  rw [le_div_iff₀ (pow_pos hR _),mul_comm,← length_scaled hf hR]
  have he := (RoundJets.estimate m).choose_spec.2 (F := scaled R F) (c := c)
    (w := WithLp.toLp 2 (Y,z)) (γ := γ) (j := j) ScaledPhase.open_B
    (scaled_smooth hf R).contMDiffOn hY hz hγ b
  exact he.trans (mul_le_mul_of_nonneg_left (hj c z hz rfl) (roundCost_pos m).le)

theorem physical (hf : ContMDiff I 𝓘(ℝ,E) ∞ F) (hR : 0 < R)
    (hx : R⁻¹ • x ∈ ScaledPhase.B) (hγ : degree γ + j ≤ m)
    (hj : ∀ c : Index, ∀ w : W, w.fst ∈ ScaledPhase.B → w.snd ∈ U →
      jet m (pullback c (scaled R F)) w ≤ A)
    (b : Frame p) :
    length b (mixed F γ j x p) ≤ roundCost m * A / R^degree γ := by
  simpa only [smul_inv_smul₀ hR.ne'] using
    transfer hf hR hx hγ (fun c z hz _ => hj c (WithLp.toLp 2 (_,z)) hx hz) b

end Curvature.Exterior.Phase
