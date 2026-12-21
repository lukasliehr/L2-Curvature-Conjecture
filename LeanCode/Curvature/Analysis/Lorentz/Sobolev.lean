import Curvature.Analysis.Lorentz.Two
import Curvature.Analysis.Lorentz.Sobolev.Smooth
import Curvature.Sobolev.Homogeneous

/-!
# Euclidean Sobolev and Lorentz bounds

Part 3, Lemma 11.27 (st:x3-011:euclidean-lorentz-sobolev).
The compact scalar H¹ case follows from a joint approximation
and lower semicontinuity of the Lorentz size. In fact the same
estimate holds for all H¹ arrays with the Hilbert tuple gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Lorentz
open Sobolev (Domain Gradient classicalGradient axis S₃)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Domain 3 → E} {a : ℝ} {x : Domain 3} {φ : ℝ → ℝ}

variable {G : Domain 3 → Gradient 3 E}

/-- The approximants converge almost everywhere in the target and
strongly in the L² norm of the ordered gradient. -/
theorem two_of_limit {u : ℕ → Domain 3 → E}
    (hk : ∀ n, HasCompactSupport (u n)) (hc : ∀ n, ContDiff ℝ ∞ (u n))
    (hf : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hg : MemLp G 2)
    (ht : Tendsto (fun n => eLpNorm (classicalGradient (u n) - G) 2 volume) atTop (𝓝 0)) :
    two volume v 6 ≤ ENNReal.ofReal (6*Cθ*S₃) * eLpNorm G 2 volume := by
  have ha := ht.add (tendsto_const_nhds (x := eLpNorm G 2 volume))
  rw [zero_add] at ha
  have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (6*Cθ*S₃)) ha
    (Or.inr ENNReal.ofReal_ne_top)
  apply (two_le_liminf (by norm_num : (0:ℝ) < 6) hf).trans
  apply le_trans _ hb.liminf_eq.le
  refine liminf_le_liminf (.of_forall fun n => ?_)
  have hd : ContDiff ℝ 1 (u n) := (hc n).of_le (by simp)
  have hD := Sobolev.classicalGradient_memLp hd (hk n) 2
  have h := eLpNorm_add_le (hD.1.sub hg.1) hg.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))
  rw [sub_add_cancel] at h
  exact (compact_two hd (hk n)).trans (mul_le_mul_right h _)

theorem weak_sobolev [FiniteDimensional ℝ E]
    (hv : Sobolev.HasWeakGradient ⊤ v G) (hg : MemLp G 2) (h₂ : MemLp v 2) :
    eLpNorm v 6 volume + two volume v 6 ≤
      ENNReal.ofReal (S₃ * (1 + 6*Cθ)) * eLpNorm G 2 volume := by
  obtain ⟨_,hk,hc,hf,ht⟩ :=
    Sobolev.exists_three_approximation hv hg (Or.inr (Sobolev.memLp_radialQuotient h₂))
  exact combined (Sobolev.sobolev_three_of_limit hk hc hf hg ht).2
    (two_of_limit hk hc hf hg ht)

theorem scalar_sobolev {w : Domain 3 → ℝ} {D : Domain 3 → Gradient 3 ℝ}
    (hw : Sobolev.HasWeakGradient ⊤ w D) (hD : MemLp D 2) (h₂ : MemLp w 2) :
    eLpNorm w 6 volume + two volume w 6 ≤
      ENNReal.ofReal (S₃ * (1 + 6*Cθ)) * eLpNorm D 2 volume :=
  weak_sobolev hw hD h₂

end Curvature.Lorentz
