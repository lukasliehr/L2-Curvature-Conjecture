import Curvature.Parabolic.Composition.GammaCompact
import Curvature.Parabolic.Fourier.Components

/-!
# Target components of the substitution map

Orthogonal projection onto a coordinate can only decrease each
summand of the mixed seminorm. Reassembling the output in the
Sobolev square sum costs the square root of the target dimension.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (directional Hs)

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_word {f : D → E} (hf : ContDiff ℝ ∞ f) (l : List D) :
    ContDiff ℝ ∞ (directional l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem word_linear {f : D → E} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (l : List D) :
    directional l (L ∘ f) = L ∘ directional l f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    have hd := ((smooth_word hf l).differentiable (by simp) x).hasFDerivAt
    rw [directional,ih]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp x hd).fderiv v

variable {ι : Type*} [Fintype ι]

theorem gamma_proj {G : X × Z → EuclideanSpace ℝ ι} (hG : ContDiff ℝ ∞ G)
    (i : ι) (n : ℕ) (ρ : ℝ) : Γ (EuclideanSpace.proj i ∘ G) n ρ ≤ Γ G n ρ := by
  unfold Γ
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    iSup_mono fun y => iSup_mono fun z => iSup_mono fun _ => ?_
  rw [word_linear hG]
  exact enorm_le_iff_norm_le.mpr (PiLp.norm_apply_le _ i)

def dimensionFactor (ι : Type*) [Fintype ι] : ℝ := max 1 (Real.sqrt (Fintype.card ι))

theorem dimensionFactor_one (ι : Type*) [Fintype ι] : 1 ≤ dimensionFactor ι :=
  le_max_left _ _

theorem assemble_le {s : ℝ} {d : ℕ} (f : ι → Hs.realSpace s d ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖assemble s d ι f‖ ≤ dimensionFactor ι * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [assemble_norm_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hf i) 2

end Curvature.Parabolic.Composition
