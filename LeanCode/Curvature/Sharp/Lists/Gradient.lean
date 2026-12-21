import Curvature.Sharp.Lists.Weak

/-!
# Projections and conjugation for weak slice gradients

The exceptional set of times is fixed before the choice of test
functions. The spatial L² term and the time-second mixed norm
are treated separately, with the original Euclidean gradient.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Sobolev (Gradient HasWeakGradient gradient_norm_sq)

namespace Lists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {T : ℝ} {u : ℝ × X → V} {g : ℝ × X → Gradient 2 V}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (i : ι)

def gradPost (L : V →L[ℝ] ℂ) (z : Gradient 2 V) : Gradient 2 ℂ :=
  WithLp.toLp 2 fun a => L (z a)

omit [CompleteSpace V] in
theorem gradPost_mem (L : V →L[ℝ] ℂ) (hg : MemLp g 2 (slab T)) :
    MemLp (gradPost L ∘ g) 2 (slab T) :=
  memLp_piLp_iff.mpr fun a => L.comp_memLp' (hg.eval_piLp a)

theorem gradPost_weak (L : V →L[ℝ] ℂ)
    (hu : ∀ᵐ t ∂time T, HasWeakGradient ⊤ (fun x => u (t,x)) (fun x => g (t,x))) :
    ∀ᵐ t ∂time T, HasWeakGradient ⊤ (fun x => L (u (t,x))) (fun x => gradPost L (g (t,x))) :=
  hu.mono fun _ h => ⟨L.locallyIntegrableOn_comp h.1,fun a => (h.2 a).postcomp L⟩

omit [CompleteSpace V] in
theorem coord_gradient (T : ℝ) (u : ℝ × X → V) (g : ℝ × X → Gradient 2 V) :
    eLpNorm (gradPost ((coord b i).restrictScalars ℝ) ∘ g) 2 (slab T) +
      Q T (coord b i ∘ u) ≤ eLpNorm g 2 (slab T) + Q T u := by
  refine add_le_add (eLpNorm_mono fun z => ?_) (Q_coord b i T u)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [gradient_norm_sq,gradient_norm_sq]
  exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (coord_norm b i _) 2

theorem conj_gradient (T : ℝ) (v : ℝ × X → ℂ) (g : ℝ × X → Gradient 2 ℂ) :
    eLpNorm (gradPost Complex.conjCLE.toContinuousLinearMap ∘ g) 2 (slab T) +
      Q T (star v) = eLpNorm g 2 (slab T) + Q T v := by
  rw [Q_star]
  refine congrArg (· + Q T v) (eLpNorm_congr_norm_ae (.of_forall fun z => ?_))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradient_norm_sq,gradient_norm_sq]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (Complex.norm_conj _)

end Lists
end Curvature.Sharp
