import Curvature.Elliptic.ReferenceLapse.TensorSix
import Curvature.Sequence.Holder

/-!
# Low norms of arrays on a leaf in comparable coordinates

Lemma `st:fm154-4:array-six`. The identity is a comparable global chart, so the tensor Sobolev
lemma for functions with values in a Euclidean space gives the sixth norm with no factor from the
rank. The exponents between two and six follow by interpolation of the length.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab

open CoordinateDensity (Comparable)
open Elliptic.ReferenceLapse (covectorLength covectorLength_frame)
open Sobolev (S₃)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

/-- Between the exponents two and six a norm is at most the larger endpoint norm. -/
theorem norm_between {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] {μ : Measure Y}
    {f : Y → V} (hf : Measurable fun y => ‖f y‖) {p : ℝ≥0∞} (h₂ : 2 ≤ p) (h₆ : p ≤ 6) :
    eLpNorm f p μ ≤ max (eLpNorm f 2 μ) (eLpNorm f 6 μ) := by
  have ht : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) h₆
  obtain ⟨q,hq⟩ : ∃ q, q = p.toReal := ⟨_,rfl⟩
  have hq₂ : 2 ≤ q := by simpa [hq] using ENNReal.toReal_mono ht h₂
  have hq₆ : q ≤ 6 := by simpa [hq] using ENNReal.toReal_mono (by norm_num) h₆
  have hq₀ : 0 < q := by linarith
  have h₁ : 3/q ≤ 3/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq₂
  have h₃ : 3/6 ≤ 3/q := div_le_div_of_nonneg_left (by norm_num) hq₀ hq₆
  have hθ : 3/2 - 3/q ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have he : ENNReal.ofReal (1-(3/2-3/q)) / 2 + ENNReal.ofReal (3/2-3/q) / 6 = p⁻¹ := by
    have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    have h6 : (6:ℝ≥0∞) = ENNReal.ofReal 6 := (ENNReal.ofReal_ofNat 6).symm
    have hp : p = ENNReal.ofReal q := by rw [hq,ENNReal.ofReal_toReal ht]
    rw [h2,h6,hp,← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr hθ.2) (by norm_num))
        (div_nonneg hθ.1 (by norm_num)),← ENNReal.ofReal_inv_of_pos hq₀]
    congr 1
    field_simp
    ring
  refine (Sequence.interpolation hf hθ he).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow (le_max_left _ (eLpNorm f 6 μ)) (sub_nonneg.mpr hθ.2))
    (ENNReal.rpow_le_rpow (le_max_right (eLpNorm f 2 μ) _) hθ.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,
    ENNReal.rpow_one]

theorem pullback_self (g : BilinearField I X) :
    CoordinateDensity.pullback (d := 3) g (Diffeomorph.refl I X ∞).symm = g := by
  funext x
  have h : mfderiv I I (id : X → X) x = ContinuousLinearMap.id ℝ X := mfderiv_id
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change g x (mfderiv I I (id : X → X) x u) (mfderiv I I (id : X → X) x v) = g x u v
  rw [h]
  rfl

variable {g : BilinearField I X} (hg : IsRiemannian I g) {N : ℕ}
    {u : X → EuclideanSpace ℝ (Fin N)}

/-- The squared length of the differential of an array is the sum over its components. -/
theorem covectorLength_components (hu : ContMDiff I 𝓘(ℝ,EuclideanSpace ℝ (Fin N)) ∞ u) (x : X) :
    covectorLength hg (mvfderiv I u x) = √(∑ i, hg.differentialNorm (fun y => u y i) x ^ 2) := by
  obtain ⟨B⟩ := DivCurl.frame_nonempty hg (by simp) x
  have hd (i : Fin N) (v : TangentSpace I x) :
      (show ℝ from mfderiv I 𝓘(ℝ) (fun y => u y i) x v) = mvfderiv I u x v i := by
    let P : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hP : MDifferentiableAt 𝓘(ℝ,EuclideanSpace ℝ (Fin N)) 𝓘(ℝ) P (u x) :=
      P.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    refine (mfderiv_comp_apply x hP ((hu x).mdifferentiableAt (by simp)) v).trans ?_
    rw [mfderiv_eq_fderiv,P.fderiv]
    rfl
  rw [covectorLength_frame hg B.property]
  simp only [DivCurl.differentialNorm_sq hg _ B,hd]
  rw [Finset.sum_comm]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => EuclideanSpace.real_norm_sq_eq _)

/-- **Lemma** `st:fm154-4:array-six`. The measure is `√det g dx` by `CoordinateDensity.volume_eq`.
The first bound is trivial if the differential is not square integrable. -/
theorem array_norms {Λ : ℝ} (hΛ : 1 ≤ Λ) (h : Comparable (d := 3) g Λ)
    (hu : ContMDiff I 𝓘(ℝ,EuclideanSpace ℝ (Fin N)) ∞ u) :
    ((eLpNorm u 2 (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) < ⊤ ∨
        eLpNorm u 4 (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) < ⊤) →
      eLpNorm u 6 (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) ≤
        ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
          eLpNorm (fun x => √(∑ i, hg.differentialNorm (fun y => u y i) x ^ 2)) 2
            (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ))) ∧
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 6 →
      eLpNorm u p (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) ≤
        max (eLpNorm u 2 (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)))
          (eLpNorm u 6 (hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ))) := by
  refine ⟨fun hN => ?_,fun p h₂ h₆ => norm_between hu.continuous.norm.measurable h₂ h₆⟩
  have H := Elliptic.ReferenceLapse.array_six hg (Diffeomorph.refl I X ∞)
    (EuclideanSpace.basisFun (Fin 3) ℝ) hΛ (by rw [pullback_self]; exact h) hu hN
  simpa only [covectorLength_components hg hu] using H

end Curvature.ProductSlab
