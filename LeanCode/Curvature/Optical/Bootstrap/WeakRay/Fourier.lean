import Curvature.Sharp.MixedL4

/-!
# Terminal supremum from two scalar derivative lists

In `st:fd112-2:weak-ray` the integrated estimates control the
individual coordinate derivatives. Form a single L² gradient
and apply the fixed-plane estimate with the same cutoff. The
positive-frequency sum is bounded by the two full scalar sums.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff kernelConstant realProject)
open Sharp.MixedL4 (grad_sum real_coordinate real_gradient sum_partials)
open Sobolev (L2Class Gradient HasWeakGradient axis)

variable (C : Cutoff) {u : X → ℝ} {v : Fin 2 → L2Class 2 ℝ} {B : ℝ≥0∞}

theorem projected_sum {g : L2Class 2 (Gradient 2 ℝ)}
    (hv : ∀ i, ⇑(v i) =ᵐ[volume] fun x => g x i) :
    (∑' j : ℕ, ‖realProject C (j+1) g‖ₑ) ≤ ∑ i, ∑' j, ‖realProject C j (v i)‖ₑ := by
  refine le_trans ?_ (sum_partials fun i j => ‖realProject C j (v i)‖ₑ)
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [Lp.enorm_def]
  refine (grad_sum (Lp.memLp (realProject C (j+1) g))).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (real_coordinate C (j+1) (hv i)).symm

theorem terminal_sup (hu : ContDiff ℝ 1 u) (hm : MemLp u 2 volume)
    (hv : ∀ i, ⇑(v i) =ᵐ[volume] fun x => fderiv ℝ u x (axis i))
    (hb : ∀ i, (∑' j, ‖realProject C j (v i)‖ₑ) ≤ B) :
    eLpNorm u ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * (eLpNorm u 2 volume + 2 * B) := by
  let G (x : X) : Gradient 2 ℝ := WithLp.toLp 2 fun i => v i x
  have hg : MemLp G 2 volume := memLp_piLp_iff.mpr fun i => Lp.memLp (v i)
  have he (i : Fin 2) : ⇑(v i) =ᵐ[volume] fun x => hg.toLp G x i :=
    hg.coeFn_toLp.symm.mono fun _ hx => congrArg (fun w : Gradient 2 ℝ => w i) hx
  have hw : HasWeakGradient ⊤ (hm.toLp u) (hg.toLp G) := by
    refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i => ?_⟩
    exact (Sharp.classical_weak (Ω := ⊤) hu.contDiffOn i).congr
      (ae_restrict_of_ae hm.coeFn_toLp.symm) (ae_restrict_of_ae ((hv i).symm.trans (he i)))
  refine (eLpNorm_congr_ae hm.coeFn_toLp.symm).trans_le ((real_gradient C hw).trans ?_)
  rw [Lp.enorm_def,eLpNorm_congr_ae hm.coeFn_toLp]
  refine mul_le_mul_right (add_le_add le_rfl ((projected_sum C he).trans ?_)) _
  rw [Fin.sum_univ_two,two_mul]
  exact add_le_add (hb 0) (hb 1)

end Curvature.Optical.Bootstrap.WeakRay
