import Curvature.Elliptic.ScalarChart.Classical
import Curvature.Geometry.HarmonicBackground.Calculus
import Curvature.LinearAlgebra.Determinant

/-!
# Differentiating the inverse matrix and the density

Part 7, the two derivative formulas of `st:fd038-2:coefficients`. Both are stated first for
a map from any normed space, differentiable within any set. Spatial partial derivatives and
time derivatives within an interval, including its endpoints, are the two special cases.
-/

open Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.ScalarChart

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : F → Mat}
    {D : F →L[ℝ] Mat} {S : Set F} {y : F}

/-- `∂(G⁻¹) = -G⁻¹ (∂G) G⁻¹`. -/
theorem differential_inverse (h : HasFDerivWithinAt G D S y) (hp : (G y).det ≠ 0) :
    ∃ L : F →L[ℝ] Mat, HasFDerivWithinAt (fun z => (G z)⁻¹) L S y ∧
      ∀ v, L v = -(G y)⁻¹ * D v * (G y)⁻¹ := by
  obtain ⟨hs, hd⟩ := HarmonicBackground.inverse_frobenius hp
  exact ⟨_, (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt y h,
    fun v => hd (D v)⟩

private theorem det_smooth : ContDiff ℝ ∞ (fun A : Mat => A.det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun _ _ => contDiff_const.mul
    (contDiff_prod fun _ _ => (RicciCoordinates.coord _ _).contDiff)

/-- Jacobi's formula for the Fréchet derivative of the determinant. -/
theorem det_differential {A : Mat} (hA : A.det ≠ 0) (K : Mat) :
    fderiv ℝ (fun B : Mat => B.det) A K = A.det * (A⁻¹ * K).trace := by
  have hl : HasDerivAt (fun s : ℝ => A + s • K) K 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const K).const_add A
    rw [one_smul] at h
    exact h
  have h₀ : A + (0:ℝ) • K = A := by rw [zero_smul, add_zero]
  have hd : HasFDerivAt (fun B : Mat => B.det) (fderiv ℝ (fun B : Mat => B.det) A)
      (A + (0:ℝ) • K) := by
    rw [h₀]
    exact (det_smooth.differentiable (by simp) A).hasFDerivAt
  have hc := hasDerivAt_det hl (by rwa [h₀])
  rw [h₀] at hc
  exact (hd.comp_hasDerivAt (0:ℝ) hl).unique hc

/-- `∂√(det G) = ½ √(det G) tr(G⁻¹ ∂G)`. -/
theorem differential_density (h : HasFDerivWithinAt G D S y) (hp : 0 < (G y).det) :
    ∃ L : F →L[ℝ] ℝ, HasFDerivWithinAt (fun z => √(G z).det) L S y ∧
      ∀ v, L v = 1/2 * √(G y).det * ((G y)⁻¹ * D v).trace := by
  have hd := ((det_smooth.differentiable (by simp) (G y)).hasFDerivAt.comp_hasFDerivWithinAt y
    h).sqrt hp.ne'
  refine ⟨_, hd, fun v => ?_⟩
  have hs := Real.sqrt_pos.mpr hp
  have he : ((1 / (2 * √(G y).det)) • (fderiv ℝ (fun B : Mat => B.det) (G y)).comp D) v =
      1 / (2 * √(G y).det) * ((G y).det * ((G y)⁻¹ * D v).trace) :=
    congrArg (1 / (2 * √(G y).det) * ·) (det_differential hp.ne' (D v))
  refine he.trans ?_
  nth_rw 2 [← Real.sq_sqrt hp.le]
  field_simp

end General

/-- Both formulas in every spatial direction, in particular for `∂₁, ∂₂, ∂₃`. -/
theorem Metric.spatial_derivative {g : Field Mat} (hg : Metric g) (x v : Point) :
    fderiv ℝ (fun y => (g y)⁻¹) x v = -(g x)⁻¹ * fderiv ℝ g x v * (g x)⁻¹ ∧
    fderiv ℝ (ρ g) x v = 1/2 * ρ g x * ((g x)⁻¹ * fderiv ℝ g x v).trace := by
  have h := (hg.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt (s := univ)
  have hp := (hg.positive x).det_pos
  obtain ⟨L, hL, he⟩ := differential_inverse h hp.ne'
  obtain ⟨N, hN, hn⟩ := differential_density h hp
  rw [hasFDerivWithinAt_univ] at hL hN
  exact ⟨(congrArg (· v) hL.fderiv).trans (he v), (congrArg (· v) hN.fderiv).trans (hn v)⟩

section Time

variable {G : ℝ → Field Mat} {J : Set ℝ} {t : ℝ} {x : Point} {K : Mat}

/-- Both formulas for a time derivative within any set of times. -/
theorem Metric.time_hasDeriv (hg : Metric (G t))
    (h : HasDerivWithinAt (fun s => G s x) K J t) :
    HasDerivWithinAt (fun s => (G s x)⁻¹) (-(G t x)⁻¹ * K * (G t x)⁻¹) J t ∧
    HasDerivWithinAt (fun s => ρ (G s) x) (1/2 * ρ (G t) x * ((G t x)⁻¹ * K).trace) J t := by
  have hp := (hg.positive x).det_pos
  obtain ⟨L, hL, he⟩ := differential_inverse h.hasFDerivWithinAt hp.ne'
  obtain ⟨N, hN, hn⟩ := differential_density h.hasFDerivWithinAt hp
  have h₁ : ContinuousLinearMap.toSpanSingleton ℝ K 1 = K := by simp
  have hl := hL.hasDerivWithinAt
  have hd := hN.hasDerivWithinAt
  rw [he 1, h₁] at hl
  rw [hn 1, h₁] at hd
  exact ⟨hl, hd⟩

/-- A smooth family of chart metrics on a time interval, with one-sided time derivatives at
the endpoints that belong to the interval. The inverse and the density are smooth too. -/
theorem time_derivative (hJ : UniqueDiffOn ℝ J)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × Point => G z.1 z.2) (J ×ˢ univ))
    (hg : ∀ s ∈ J, Metric (G s)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => (G z.1 z.2)⁻¹) (J ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => ρ (G z.1) z.2) (J ×ˢ univ) ∧
    ∀ t ∈ J, ∀ x, let K := derivWithin (fun s => G s x) J t
      HasDerivWithinAt (fun s => G s x) K J t ∧
      derivWithin (fun s => (G s x)⁻¹) J t = -(G t x)⁻¹ * K * (G t x)⁻¹ ∧
      derivWithin (fun s => ρ (G s) x) J t = 1/2 * ρ (G t) x * ((G t x)⁻¹ * K).trace := by
  have hp (z : ℝ × Point) (hz : z ∈ J ×ˢ (univ : Set Point)) : 0 < (G z.1 z.2).det :=
    ((hg z.1 hz.1).positive z.2).det_pos
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun t ht x => ?_⟩
  · exact (HarmonicBackground.inverse_frobenius (hp z hz).ne').1.comp_contDiffWithinAt z (hG z hz)
  · exact (det_smooth.contDiffAt.comp_contDiffWithinAt z (hG z hz)).sqrt (hp z hz).ne'
  · intro K
    have hc : ContDiffOn ℝ ∞ (fun s => G s x) J :=
      hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ x⟩
    have h : HasDerivWithinAt (fun s => G s x) K J t :=
      (hc.differentiableOn (by simp) t ht).hasDerivWithinAt
    obtain ⟨hi, hd⟩ := (hg t ht).time_hasDeriv h
    exact ⟨h, hi.derivWithin (hJ t ht), hd.derivWithin (hJ t ht)⟩

end Time

end Curvature.Elliptic.ScalarChart
