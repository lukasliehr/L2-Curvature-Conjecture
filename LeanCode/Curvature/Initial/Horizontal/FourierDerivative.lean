import Curvature.Initial.Horizontal.FourierDerivative.Operator
import Curvature.Initial.Horizontal.FourierDerivative.Weight

/-!
# Recovery of one and a half horizontal derivatives

Lemma `st:fd062-2:fourier-derivative`. Classical first derivatives
determine weak derivatives of the actual L² classes. The recovery
bound uses the exact unweighted norm and two half-order terms.
The operator at arbitrary real order and its distributional
interpretation are in `FourierDerivative.Operator`.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.Horizontal.FourierDerivative

open Parabolic.Graph (Plane)
open Sobolev (L2Class Hs axis)
open Sobolev.VectorDistribution (complexInjection L1Loc)
open ForcedStrip.Norms (Horizontal Represents size physical)
set_option backward.isDefEq.respectTransparency false

variable {f : Plane → ℂ} {g : Fin 2 → Horizontal (1/2)}

def part (i : Fin 2) (f : Plane → ℂ) (x : Plane) := fderiv ℝ f x (axis i)

theorem components (hf : ContDiff ℝ 1 f) (h₂ : MemLp f 2 volume)
    (hg : ∀ i, Represents (part i f) (g i)) :
    component (h₂.toLp f) g := by
  intro i
  have he : ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) (g i)) =ᵐ[volume] part i f :=
    physical ((hg i).lower (by norm_num : (0:ℝ) ≤ 1/2))
  have hw := (Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume)
    hf.contDiffOn (axis i)).congr (ae_restrict_of_ae h₂.coeFn_toLp.symm)
      (ae_restrict_of_ae he.symm)
  exact (Hs.fourier_physical (by norm_num) (g i)).symm.trans
    ((Sobolev.weak_coordinate_fourier i _ _).mp hw)

theorem recover (hf : ContDiff ℝ 1 f) (h₂ : MemLp f 2 volume)
    (hg : ∀ i, Represents (part i f) (g i)) :
    ∃ u : Horizontal (3/2), Represents f u ∧
      ‖u‖^2 ≤ ‖h₂.toLp f‖^2 + 2 * ∑ i, ‖g i‖^2 := by
  obtain ⟨u,hu,hh⟩ := recovery (components hf h₂ hg)
  have he := h₂.locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine ⟨u,⟨he,?_⟩,hh⟩
  rw [Sobolev.VectorDistribution.complexInjection_physical
    (by norm_num : (0:ℝ) ≤ 3/2)]
  apply congrArg L1Loc.injection
  apply L1Loc.ext
  exact (L1Loc.repr_ofFunction ℂ _).trans
    ((show ⇑(Hs.physical (by norm_num) u) =ᵐ[volume] f from by rw [hu]; exact h₂.coeFn_toLp).trans
      (L1Loc.repr_ofFunction ℂ he).symm)

theorem recover_size (hf : ContDiff ℝ 1 f) (h₂ : MemLp f 2 volume)
    (hg : ∀ i, size (1/2) (part i f) ≠ ⊤) :
    size (3/2) f ≠ ⊤ ∧ size (3/2) f ^ 2 ≤ eLpNorm f 2 volume ^ 2 +
      2 * ∑ i, size (1/2) (part i f) ^ 2 := by
  choose v hv using fun i => ForcedStrip.Norms.finite_iff.mp (hg i)
  obtain ⟨u,hu,h⟩ := recover hf h₂ hv
  refine ⟨ForcedStrip.Norms.finite_iff.mpr ⟨u,hu⟩,?_⟩
  simp_rw [hu.size_eq,fun i => (hv i).size_eq]
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hh
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.ofReal_ofNat,
    Lp.enorm_def,eLpNorm_congr_ae h₂.coeFn_toLp] using hh

end Curvature.Initial.Horizontal.FourierDerivative
