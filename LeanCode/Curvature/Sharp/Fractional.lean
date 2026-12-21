import Curvature.Sharp.Fractional.Comparison

/-!
# Fractional multipliers on the plane

Theorem 23.23 (`sc:sharp:fractional-multiplier`). Use the same
positive constant for every input and the original common Fourier
representative, with exact weight in the two scalar norms.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient HasWeakGradient)
open Sequence (ellTwo)
variable {s : ℝ} (C : Cutoff)


open Fractional (cost mass_pos cost_pos size_bound mulOp mul_ae)
open Sobolev (Hs)

include C
theorem multiplier (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {m : X → ℂ} {g : X → Gradient 2 ℂ}, MemLp m ⊤ volume → MemLp g 2 volume →
        HasWeakGradient ⊤ m g → ∀ {u v : L2Class 2 ℂ},
          ⇑v =ᵐ[volume] (fun x => m x * u x) → hSize s (𝓕 u : L2Class 2 ℂ) < ⊤ →
          hSize s (𝓕 v : L2Class 2 ℂ) ≤ ENNReal.ofReal K *
            (eLpNorm m ⊤ volume + eLpNorm g 2 volume) * hSize s (𝓕 u : L2Class 2 ℂ) :=
  ⟨cost s,cost_pos hs,fun {_ _} hm hg hw {_ _} he _ => size_bound C hs hm hg hw he⟩

theorem multiplier_Hs (hs : s ∈ Ioo (0:ℝ) 1)
    {m : X → ℂ} {g : X → Gradient 2 ℂ} (hm : MemLp m ⊤ volume)
    (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g) (f : H s ℂ) :
    ∃ w : H s ℂ, ⇑(Hs.physical hs.1.le w) =ᵐ[volume]
        (fun x => m x * Hs.physical hs.1.le f x) ∧
      ‖w‖ ≤ cost s * ((eLpNorm m ⊤ volume).toReal + (eLpNorm g 2 volume).toReal) * ‖f‖ := by
  let v := mulOp hm (Hs.physical hs.1.le f)
  have he : ⇑v =ᵐ[volume] fun x => m x * Hs.physical hs.1.le f x := mul_ae hm _
  have hb := size_bound C hs hm hg hw he
  rw [hSize_congr s (Hs.fourier_physical hs.1.le f),hSize_frequency] at hb
  have hh : ENNReal.ofReal (cost s) * (eLpNorm m ⊤ volume + eLpNorm g 2 volume) *
      ‖f‖ₑ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hm.2,hg.2⟩)) enorm_lt_top
  obtain ⟨w,hw',_⟩ := (finite_iff (s := s)
    (Lp.aestronglyMeasurable (𝓕 v : L2Class 2 ℂ))).mp (hb.trans_lt hh)
  have hf : Hs.physical hs.1.le w = v :=
    (Lp.fourierTransformₗᵢ X ℂ).injective (Lp.ext
      ((Hs.fourier_physical hs.1.le w).trans hw'))
  refine ⟨w,by rwa [hf],?_⟩
  rw [← hSize_congr s hw',hSize_frequency] at hb
  have hn := ENNReal.toReal_mono hh.ne hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (cost_pos hs).le,
    ENNReal.toReal_add hm.2.ne hg.2.ne,toReal_enorm,toReal_enorm] at hn

end Curvature.Sharp
