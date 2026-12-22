import Curvature.Optical.Bootstrap.WeakRay.Terminal.Ray
import Curvature.Sharp.Single.Local
import Curvature.Sharp.Euclidean.Energy

/-!
# The localized terminal bounds for the weak ray estimate

For `st:fd112-2:weak-ray` use the essential bound on one factor of
the localized ray norm. On the other factor discard the cutoff and
apply Tonelli to the full input. In particular no derivative of
the cutoff enters these estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff time slab Q xt)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff energy_of_ae)
open Heat (Profiles)

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {θ : X → ℝ} {F : PlaneEvent → ListSpace r}

theorem terminal_bulk (hb : ∀ x, θ x ∈ Icc 0 1) (hF : ContinuousOn F (Planar.strip s))
    (hq : Q s (fun z => θ z.2 • F z) < ⊤) :
    eLpNorm (terminal A θ F) 2 volume ≤ Q s (fun z => θ z.2 • F z) * eLpNorm F 2 (slab s) := by
  let G := fun z : PlaneEvent => θ z.2 • F z
  have hm : AEStronglyMeasurable F (slab s) := by
    rw [Sharp.slab_closed]
    exact hF.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have he (x : X) : eLpNorm (fun t => G (t,x)) 2 (time s) ≤
      eLpNorm (fun t => F (t,x)) 2 (time s) := by
    refine eLpNorm_mono fun t => ?_
    dsimp only [G]
    rw [norm_smul,Real.norm_of_nonneg (hb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2
  have hf : Q s G ^ 2 ≠ ⊤ := (ENNReal.pow_lt_top (n := 2) hq).ne
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [← Sharp.xt_two hm,mul_pow,RaySup.sq_norm,xt,RaySup.sq_norm,
    ← lintegral_const_mul' _ _ hf]
  refine lintegral_mono_ae ?_
  filter_upwards [Sharp.ray_le s G] with x hx
  rw [enorm_eq_self,← mul_pow]
  apply ENNReal.pow_le_pow_left
  exact (terminal_ray A θ hF x).2.trans (by rw [sq]; exact mul_le_mul' hx (he x))

theorem terminal_bounds (hθ : ContDiff ℝ ∞ θ) (hk : HasCompactSupport θ)
    (hb : ∀ x, θ x ∈ Icc 0 1) (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (he : energy s F < ⊤) :
    Q s (fun z => θ z.2 • F z) < ⊤ ∧
    Q s (fun z => θ z.2 • F z) ^ 2 ≤ 2 * eLpNorm (terminal A θ F) ⊤ volume ∧
    MemLp (terminal A θ F) 2 volume ∧
    eLpNorm (terminal A θ F) 2 volume ≤ Q s (fun z => θ z.2 • F z) * energy s F := by
  have hq := terminal_Q_finite A hθ hk hF
  have hm : MemLp (terminal A θ F) 2 volume :=
    (terminal_smooth A hθ hF).continuous.memLp_of_hasCompactSupport (terminal_compact A hk F)
  refine ⟨hq,terminal_lower A θ hF.continuousOn,hm,
    (terminal_bulk A hb hF.continuousOn hq).trans (mul_le_mul_right ?_ _)⟩
  obtain ⟨u,hu⟩ := (energy_finite_iff F).mp he
  rw [energy_of_ae hu,eLpNorm_congr_ae hu,Sharp.RealEnergy.size]
  exact le_trans le_add_self le_self_add

end Curvature.Optical.Bootstrap.WeakRay
