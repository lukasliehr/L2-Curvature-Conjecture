import Curvature.Extension.Radial.RightInverse.Norms
import Curvature.Extension.Radial.RightInverse.Sign

/-!
# Two simultaneous inverses with exterior support

`sc:ce-radial:momentum-right-inverse`. The pointwise integral formulas
agree a.e. with a bounded operator on the source Hilbert class, with
symmetric and trace-free fields in the appropriate slots. The complete
translation-derivative formula is `Q_iterated_repr` and `shifted_iterated`.
`Q_translate` expresses covariance, `L0_Q_repr` gives the translated weak
equations and `Q_solves` gives both whole-space equations and support.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial
open Weighted Classical
open scoped RightInverse

variable {f : X → SourceValue}

theorem SourceMem.formula (hf : SourceMem f) (χ : Transition) (h : X) :
    matrixField (Q χ h hf.toY).val.fst.repr =ᵐ[volume] raw K₂ χ h (fun x => (f x).fst) ∧
    matrixField (Q χ h hf.toY).val.snd.repr =ᵐ[volume] raw K₁ χ h (fun x => (f x).snd) := by
  obtain ⟨hl, hd⟩ := Q_repr χ h hf.toY
  unfold raw at *
  rw [kernelSum_congr _ _ hf.represents.1] at hl
  rw [kernelSum_congr _ _ hf.represents.2] at hd
  exact ⟨hl, hd⟩

theorem SourceMem.solves (hf : SourceMem f) (χ : Transition) (he : Outside f) :
    let z := Q χ 0 hf.toY
    ExteriorCorrection z ∧ L ⊤ (matrixField z.val.fst.repr) =ᵐ[volume] (fun x => (f x).fst) ∧
      D ⊤ (matrixField z.val.snd.repr) =ᵐ[volume] (fun x => (f x).snd) := by
  obtain ⟨hs, hl, hd⟩ := Q_solves χ (hf.exterior he)
  exact ⟨hs, hl.trans hf.represents.1, hd.trans hf.represents.2⟩

/-- All translation derivatives are bounded with the same source norm and
the sum of the two target sizes. The constant may vary with the order. -/
theorem derivatives_estimate (χ : Transition) :
    ∃ B : ℕ → ℝ, ∀ n : ℕ, 0 ≤ B n ∧ ∀ (h : X) (v : Fin n → X)
      {f : X → SourceValue} (hf : SourceMem f),
      targetSize (iteratedFDeriv ℝ n (Q χ) h v hf.toY) ≤
        ENNReal.ofReal (B n * (∏ i, ‖v i‖)) * eLpNorm (fun x => p x • f x) 2 volume := by
  obtain ⟨C, hC⟩ := Q_derivative_norm χ
  exact ⟨C, fun n => ⟨(hC n).1, fun h v _ hf => by
    rw [← hf.norm]
    exact (hC n).2 _ _ _⟩⟩

theorem right_inverse (χ : Transition) :
    Calculus.BoundedJets (Q χ) univ ∧ ContDiff ℝ ∞ (Q χ) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ {f : X → SourceValue} (hf : SourceMem f),
      (∀ h, targetSize (Q χ h hf.toY) ≤
        ENNReal.ofReal B * eLpNorm (fun x => p x • f x) 2 volume) ∧
      (Outside f → ExteriorCorrection (Q χ 0 hf.toY) ∧ Residual.L0 (Q χ 0 hf.toY) = hf.toY) := by
  obtain ⟨B, hb, hB⟩ := Q_norm χ
  refine ⟨Q_bounded χ, Q_smooth χ, B, hb, fun {f} hf =>
    ⟨fun h => ?_, fun h => ⟨Q_exterior χ (hf.exterior h), Q_right_inverse χ (hf.exterior h)⟩⟩⟩
  rw [← hf.norm]
  exact hB _ _

end Curvature.Extension.Radial
