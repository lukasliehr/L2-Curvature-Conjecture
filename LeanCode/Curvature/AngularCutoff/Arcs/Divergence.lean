import Curvature.AngularCutoff.Arcs.Complex
import Curvature.Measure.Coarea.Parts
import Curvature.Measure.Coarea.Polar.Metric

/-!
# Divergence theorem for complex tangent fields on the round sphere

For `st:fm115-1:spherical-arcs`. The sphere is compact without boundary, so
the real integration by parts applies to the real and imaginary parts of the
field and to the conjugate of the scalar. The round metric volume is the
Euclidean surface measure. Continuously differentiable data suffice.
-/

open Filter Metric Set Manifold IsManifold Bundle Module MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Topology ComplexConjugate
noncomputable section

namespace Curvature.AngularCutoff.Arcs
open Angular (Sphere Space σ ChartPlane planeAt planeAt_eq identifyPlane tangentIncl)
open Dispersive (angularD angularD_apply angularD_comp angularGradient angularGradient_pair)
open Coarea.Polar (roundMetric round_riemannian round_volume)

local notation "I" => (𝓡 2)
local notation "R" => round_riemannian.toSmoothMetric
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Integration by parts for a real field and a complex function, with no conjugation. -/
theorem real_parts {Y : TangentField ChartPlane Sphere} (hY : ContMDiff I (I).tangent 1 (T% Y))
    {h : Sphere → ℂ} (hh : ContMDiff I 𝓘(ℝ, ℂ) 1 h) :
    Integrable (fun z => mvfderiv I h z (Y z)) σ ∧
    Integrable (fun z => ((R).divergence Y z : ℂ) * h z) σ ∧
    ∫ z, ((R).divergence Y z : ℂ) * h z ∂σ = -∫ z, mvfderiv I h z (Y z) ∂σ := by
  have hf : ContMDiff I 𝓘(ℝ, ℂ) 1 (fun _ : Sphere => (1 : ℂ)) := contMDiff_const
  have hw : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun _ : Sphere => (1 : ℝ)) := contMDiff_const
  have hk : IsCompact (tsupport (fun _ : Sphere => (1 : ℂ)) ∩ tsupport h) :=
    ((isClosed_tsupport _).inter (isClosed_tsupport h)).isCompact
  have hi := Coarea.Parts.integrable b R hY hw (fun _ => one_pos) hf hh hk
  have he := Coarea.Parts.identity b R hY hw (fun _ => one_pos) hf hh hk
  have h₁ := hi.left.base
  have h₂ := hi.divergence.base
  have hm : (R).volumeMeasure b = σ := round_volume
  rw [hm] at h₁ h₂ he
  have hz (z : Sphere) : mvfderiv I (Real.log ∘ fun _ : Sphere => (1 : ℝ)) z (Y z) = 0 := by
    have hc : (Real.log ∘ fun _ : Sphere => (1 : ℝ)) = fun _ => Real.log 1 := rfl
    rw [hc, mvfderiv_const]
    rfl
  have ho (z : Sphere) : mvfderiv I (fun _ : Sphere => (1 : ℂ)) z (Y z) = 0 := by
    rw [mvfderiv_const]
    rfl
  simp only [one_mul] at h₁
  have hd (z : Sphere) : h z * ((R).divergence Y z • (1 : ℂ)) =
      ((R).divergence Y z : ℂ) * h z := by
    rw [Complex.real_smul, mul_one, mul_comm]
  simp only [hd] at h₂
  simp only [hz, ho, zero_add, add_zero, one_smul, one_mul, hd] at he
  exact ⟨h₁, h₂, by rw [he, neg_neg]⟩

/-- The pairing of a complex field with the conjugate gradient. -/
theorem conjugate_pairing {u : Sphere → ℂ} {z : Sphere} (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u z)
    {X : Sphere → CSpace} (hX : Tangential X) :
    mvfderiv I (fun w => conj (u w)) z (reField X z) +
        Complex.I * mvfderiv I (fun w => conj (u w)) z (imField X z) =
      ∑ i, X z i * conj (grad u z i) := by
  have hd (v : TangentSpace I z) : mvfderiv I (fun w => conj (u w)) z v =
      (⟪(angularGradient (fun w => (u w).re) z).val, tangentIncl z v⟫ : ℂ) -
        Complex.I * (⟪(angularGradient (fun w => (u w).im) z).val, tangentIncl z v⟫ : ℂ) := by
    have h₀ : mvfderiv I (fun w => conj (u w)) z v =
        angularD (Complex.conjCLE ∘ u) z (identifyPlane z v) := (angularD_apply _ _ _).symm
    have h₁ := angularD_comp Complex.reCLM.differentiableAt hu (identifyPlane z v)
    have h₂ := angularD_comp Complex.imCLM.differentiableAt hu (identifyPlane z v)
    rw [ContinuousLinearMap.fderiv] at h₁ h₂
    have g₁ := (angularGradient_pair (fun w => (u w).re) z (identifyPlane z v)).trans h₁
    have g₂ := (angularGradient_pair (fun w => (u w).im) z (identifyPlane z v)).trans h₂
    rw [Submodule.coe_inner, Angular.identifyPlane_coe] at g₁ g₂
    rw [h₀, angularD_comp Complex.conjCLE.differentiableAt hu, ContinuousLinearEquiv.fderiv,
      g₁, g₂]
    apply Complex.ext <;> simp
  have h₁ : tangentIncl z (reField X z) = rePart (X z) :=
    (field_incl _ z).trans (project_tangent (hX.parts z).1)
  have h₂ : tangentIncl z (imField X z) = imPart (X z) :=
    (field_incl _ z).trans (project_tangent (hX.parts z).2)
  rw [hd, hd, h₁, h₂]
  have hs (i : Fin 3) : X z i = (rePart (X z) i : ℂ) + Complex.I * (imPart (X z) i : ℂ) := by
    rw [rePart_apply, imPart_apply, mul_comm, Complex.re_add_im]
  simp only [grad, join_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [Finset.sum_congr rfl fun i _ => by rw [hs i]]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  push_cast
  ring

/-- Both integrands are absolutely integrable, and
`∫ (div X) ū dσ = -∫ X · conj ∇u dσ`. -/
theorem divergence_theorem {u : Sphere → ℂ} {X : Sphere → CSpace}
    (hu : ContMDiff I 𝓘(ℝ, ℂ) 1 u) (hX : ContMDiff I 𝓘(ℝ, CSpace) 1 X) (ht : Tangential X) :
    Integrable (fun z => div X z * conj (u z)) σ ∧
    Integrable (fun z => ∑ i, X z i * conj (grad u z i)) σ ∧
    ∫ z, div X z * conj (u z) ∂σ = -∫ z, ∑ i, X z i * conj (grad u z i) ∂σ := by
  obtain ⟨s₁, s₂⟩ := parts_smooth (by simp) hX
  have hc : ContMDiff I 𝓘(ℝ, ℂ) 1 (fun w => conj (u w)) :=
    Complex.conjCLE.contDiff.contMDiff.comp hu
  obtain ⟨i₁, j₁, e₁⟩ := real_parts s₁ hc
  obtain ⟨i₂, j₂, e₂⟩ := real_parts s₂ hc
  have hd (z : Sphere) : div X z * conj (u z) =
      ((R).divergence (reField X) z : ℂ) * conj (u z) +
        Complex.I * (((R).divergence (imField X) z : ℂ) * conj (u z)) := by
    rw [div]
    ring
  simp only [hd, ← conjugate_pairing (hu.mdifferentiable one_ne_zero _) ht]
  refine ⟨j₁.add (j₂.const_mul _), i₁.add (i₂.const_mul _), ?_⟩
  rw [integral_add j₁ (j₂.const_mul _), integral_add i₁ (i₂.const_mul _), integral_const_mul,
    integral_const_mul, e₁, e₂]
  ring

end Curvature.AngularCutoff.Arcs
