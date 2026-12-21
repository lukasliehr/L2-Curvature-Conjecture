import Curvature.Interpolation.Quadratic
import Curvature.Interpolation.Constant
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The quadratic interpolation seminorm

The integral of Definition 23.26 uses the positive half-line
with logarithmic measure. Its finite domain is a submodule of
the original algebraic carrier.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation

variable {𝕜 Z E F : Type*} [RCLike 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u v : Z} {r t : ℝ}

/-- Logarithmic measure, extended by zero to nonpositive real numbers. -/
def logMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity fun t => ENNReal.ofReal t⁻¹

namespace Pair
variable (P : Pair 𝕜 Z E F) (s : ℝ)

def weighted (u : Z) (r : ℝ) :=
  ENNReal.ofReal (r ^ (-s)) * ENNReal.ofReal (P.K r u)

theorem measurable_weighted (hu : u ∈ P.total) : Measurable (P.weighted s u) :=
  (measurable_id.pow_const _).ennreal_ofReal.mul (P.K_measurable hu).ennreal_ofReal

def size (u : Z) := eLpNorm (P.weighted s u) 2 logMeasure

theorem size_sq (hu : u ∈ P.total) :
    P.size s u ^ 2 = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t⁻¹ * P.weighted s u t ^ 2 := by
  have he : P.size s u ^ 2 = ∫⁻ t, (P.weighted s u t)^2 ∂logMeasure := by
    simpa [size] using eLpNorm_nnreal_pow_eq_lintegral (f := P.weighted s u)
      (μ := logMeasure) (p := 2) two_ne_zero
  rw [he]
  exact lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0:ℝ)))
    (show Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) from measurable_id.inv.ennreal_ofReal)
    ((P.measurable_weighted s hu).pow_const (2:ℕ))

@[simp] theorem size_zero : P.size s 0 = 0 := by
  have he : P.weighted s 0 = 0 := by ext t; simp [weighted]
  rw [size,he,eLpNorm_zero]

theorem size_add (hu : u ∈ P.total) (hv : v ∈ P.total) :
    P.size s (u+v) ≤ P.size s u + P.size s v := by
  refine le_trans (eLpNorm_mono_enorm (g := P.weighted s u + P.weighted s v) ?_)
    (eLpNorm_add_le (P.measurable_weighted s hu).aestronglyMeasurable
      (P.measurable_weighted s hv).aestronglyMeasurable (by norm_num))
  intro t
  simp only [enorm_eq_self,Pi.add_apply,weighted,← mul_add]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (P.K_add t hu hv)).trans
    ENNReal.ofReal_add_le) _

theorem size_smul (hu : u ∈ P.total) (c : 𝕜) :
    P.size s (c • u) = ‖c‖ₑ * P.size s u := by
  have he : P.weighted s (c • u) = fun t => ‖c‖ₑ * P.weighted s u t := by
    funext t
    rw [weighted,weighted,P.K_smul _ hu,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,
      mul_left_comm]
  rw [size,he,extended_norm_scale (P.measurable_weighted s hu).aemeasurable]
  rfl

def finite : Submodule 𝕜 Z where
  carrier := {u | u ∈ P.total ∧ P.size s u < ⊤}
  zero_mem' := ⟨P.total.zero_mem,by simp⟩
  add_mem' := fun {u v} hu hv => ⟨P.total.add_mem hu.1 hv.1,
    (P.size_add s hu.1 hv.1).trans_lt (ENNReal.add_lt_top.mpr ⟨hu.2,hv.2⟩)⟩
  smul_mem' c u hu := ⟨P.total.smul_mem c hu.1,by
    rw [P.size_smul s hu.1]
    exact ENNReal.mul_lt_top enorm_lt_top hu.2⟩

theorem mem_finite : u ∈ P.finite s ↔ u ∈ P.total ∧ P.size s u < ⊤ := Iff.rfl

def seminorm : Seminorm 𝕜 (P.finite s) :=
  Seminorm.of (fun u => (P.size s u.val).toReal)
    (fun u v => by
      obtain ⟨hu,hu'⟩ := (P.mem_finite s).mp u.property
      obtain ⟨hv,hv'⟩ := (P.mem_finite s).mp v.property
      exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hu',hv'⟩).ne
        (P.size_add s hu hv)).trans_eq (ENNReal.toReal_add hu'.ne hv'.ne))
    (fun c u => by
      have hu := ((P.mem_finite s).mp u.property).1
      change (P.size s (c • u.val)).toReal = _
      rw [P.size_smul s hu,ENNReal.toReal_mul,toReal_enorm])

theorem seminorm_eq (u : P.finite s) :
    ENNReal.ofReal (P.seminorm s u) = P.size s u.val :=
  ENNReal.ofReal_toReal ((P.mem_finite s).mp u.property).2.ne

end Pair
end Curvature.Interpolation
