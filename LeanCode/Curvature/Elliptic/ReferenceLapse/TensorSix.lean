import Curvature.DivCurl.Recovery.Sobolev.Kato
import Curvature.Green.Truncation.Bundle
import Curvature.Measure.CoordinateDensity
import Curvature.Optical.RegularizedLength
import Curvature.Sharp.ClassicalWeak
import Curvature.Sobolev.Homogeneous

/-!
# A tensor Sobolev bound in a comparable chart

Lemma `st:fm154-1:tensor-six`. The regularized length `h = √(|F|² + δ²) - δ` satisfies
`h ≤ |F|` and `h ≤ |F|²/(2δ)`, so it is square integrable when F lies in L² or in L⁴. The flat
inequality in the global chart bounds its sixth norm with the constant `S₃ Λ^(3/2)`, which does
not depend on δ, and Fatou removes the regularization. The bound is proved for smooth sections of
metric bundles, for covariant tensor fields and for functions with values in a Euclidean space.
-/

open Filter MeasureTheory Set Module Manifold Bundle
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceLapse
open DivCurl.Recovery.Kato (regularize)
open CoordinateDensity (Comparable differentialLength pullback)
open Sobolev (classicalGradient classicalGradient_continuous S₃)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (z : Diffeomorph I I M X ∞) {Λ : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ X)
    (hΛ : 1 ≤ Λ) (h : Comparable (pullback g z.symm) Λ)

include hΛ in
theorem six_pos : 0 < S₃ * Λ ^ (3/2:ℝ) := by
  have := zero_lt_one.trans_le hΛ
  unfold S₃
  positivity

include z hΛ h in
/-- The scalar inequality on the manifold, for a classical function in `L²`. -/
theorem scalar_six {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f)
    (h₂ : eLpNorm f 2 (hg.volumeMeasure b) < ⊤) :
    eLpNorm f 6 (hg.volumeMeasure b) ≤ ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
      eLpNorm (differentialLength g f) 2 (hg.volumeMeasure b) := by
  have hp := zero_lt_one.trans_le hΛ
  rcases eq_top_or_lt_top (eLpNorm (differentialLength g f) 2 (hg.volumeMeasure b)) with hD | hD
  · rw [hD,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (six_pos hΛ)).ne']
    exact le_top
  have hF : ContDiff ℝ 1 (f ∘ z.symm) :=
    contMDiff_iff_contDiff.mp (hf.comp (z.symm.contMDiff.of_le (by simp)))
  have h₀ := CoordinateDensity.eLpNorm_comp_le hg z.symm b hΛ h f 2
  have h₁ := CoordinateDensity.gradient_eLpNorm_le hg z.symm b hΛ h
    (hf.mdifferentiable one_ne_zero) 2
  have h₆ := CoordinateDensity.eLpNorm_le hg z.symm b hΛ h f 6
  have hm : MemLp (classicalGradient (f ∘ z.symm)) 2 volume :=
    ⟨(classicalGradient_continuous hF).aestronglyMeasurable,
      h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)⟩
  obtain ⟨-,hs,-⟩ := Sobolev.Homogeneous.h1_l6 ℝ (G := classicalGradient (f ∘ z.symm))
    ⟨hF.continuous.aestronglyMeasurable,h₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂)⟩
    (fun j => Sharp.classical_weak hF.contDiffOn j) (memLp_piLp_iff.mp hm)
  refine h₆.trans ((mul_le_mul_right (hs.trans (mul_le_mul_right h₁ _)) _).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by unfold S₃; positivity)]
  have hq : Λ ^ (3/2:ℝ) = Λ ^ (((3:ℕ):ℝ)/(2 * (6:ℝ≥0∞).toReal)) *
      Λ ^ (1/2+((3:ℕ):ℝ)/(2 * (2:ℝ≥0∞).toReal)) := by
    rw [← Real.rpow_add hp]
    norm_num
  rw [hq]
  congr 2
  ring

/-- The regularized length is bounded by the square of the length. -/
theorem regularize_square {Y : Type*} {f : Y → ℝ} {t : ℝ} (ht : 0 < t) (x : Y) :
    regularize f t x ≤ (2*t)⁻¹ * f x ^ 2 := by
  rw [regularize,sub_le_iff_le_add]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have : ((2*t)⁻¹ * f x ^ 2 + t)^2 = f x ^ 2 + t^2 + ((2*t)⁻¹ * f x ^ 2)^2 := by
    field_simp
    ring
  rw [this]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The regularized length is square integrable when f has a finite second or fourth norm. -/
theorem regularize_finite {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hF : eLpNorm f 2 μ < ⊤ ∨ eLpNorm f 4 μ < ⊤) {t : ℝ} (ht : 0 < t) :
    eLpNorm (regularize f t) 2 μ < ⊤ := by
  have hr (x) : ‖regularize f t x‖ = regularize f t x :=
    Real.norm_of_nonneg (DivCurl.Recovery.Kato.range ht (hf x)).1
  rcases hF with h₂ | h₄
  · refine (eLpNorm_mono fun x => ?_).trans_lt h₂
    rw [hr,Real.norm_of_nonneg (hf x)]
    exact (DivCurl.Recovery.Kato.range ht (hf x)).2
  · have hq : eLpNorm (fun x => ‖f x‖ ^ (2:ℝ)) 2 μ < ⊤ := by
      rw [eLpNorm_norm_rpow f (by norm_num),show (2:ℝ≥0∞) * ENNReal.ofReal 2 = 4 by
        rw [ENNReal.ofReal_ofNat]; norm_num]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₄.ne
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (2*t)⁻¹) (.of_forall fun x => ?_) 2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq)
    rw [hr,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (hf x),Real.rpow_two]
    exact regularize_square ht x

include z hΛ h in
/-- The bound for a length whose regularizations are classical with controlled differentials.
The length has a finite second or fourth norm. -/
theorem length_six {f d : M → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ t > 0, ContMDiff I 𝓘(ℝ,ℝ) 1 (regularize f t))
    (hd : ∀ t > 0, ∀ x, differentialLength g (regularize f t) x ≤ d x)
    (hF : eLpNorm f 2 (hg.volumeMeasure b) < ⊤ ∨ eLpNorm f 4 (hg.volumeMeasure b) < ⊤) :
    eLpNorm f 6 (hg.volumeMeasure b) ≤ ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
      eLpNorm d 2 (hg.volumeMeasure b) := by
  have hb (n : ℕ) : eLpNorm (regularize f (1 / (n+1:ℝ))) 6 (hg.volumeMeasure b) ≤
      ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) * eLpNorm d 2 (hg.volumeMeasure b) := by
    have ht : (0:ℝ) < 1 / (n+1:ℝ) := by positivity
    refine (scalar_six hg z b hΛ h (hs _ ht) (regularize_finite hf hF ht)).trans
      (mul_le_mul_right (eLpNorm_mono fun x => ?_) _)
    rw [Real.norm_of_nonneg (CoordinateDensity.differentialLength_nonneg _ _ _)]
    exact (hd _ ht x).trans (le_abs_self _)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n : ℕ => regularize f (1 / (n+1:ℝ)))
    (fun n => (hs _ (by positivity)).continuous.aestronglyMeasurable) f
    (.of_forall fun x => DivCurl.Recovery.Kato.limit (hf x))).trans ?_
  exact (liminf_le_liminf (.of_forall hb)).trans_eq (liminf_const _)

section Lengths

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The two notations for the length of a real differential agree. -/
theorem differentialLength_eq (f : M → ℝ) (x : M) :
    differentialLength g f x = hg.differentialNorm f x := by
  obtain ⟨B⟩ := DivCurl.frame_nonempty hg (by simp) x
  rw [CoordinateDensity.differentialLength_frame hg B.property]
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (hg.differentialNorm_nonneg f x))
  rw [DivCurl.differentialNorm_sq hg f B]
  exact Finset.sum_congr rfl fun i _ => sq_abs _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The length of a covector at x with values in a Euclidean space. -/
def covectorLength {x : M} (L : TangentSpace I x →L[ℝ] W) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  Current.mapLength (Green.tangentBasis hg x) L.toLinearMap

omit [MeasurableSpace M] [BorelSpace M] in
/-- It is the square sum over every orthonormal tangent frame. -/
theorem covectorLength_frame {x : M} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Basis κ ℝ (TangentSpace I x)} (hB : Observer.OrthoFrame (g x).toBilinForm B)
    (L : TangentSpace I x →L[ℝ] W) :
    covectorLength hg L = √(∑ i, ‖L (B i)‖ ^ 2) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have hi (u v : TangentSpace I x) : inner ℝ u v = g x u v :=
    congrArg (fun k : BilinearField I M => k x u v) hg.bundleMetric_inner
  have ho : Orthonormal ℝ B := orthonormal_iff_ite.mpr fun i j => (hi _ _).trans (hB i j)
  refine (Current.mapLength_invariant (Green.tangentBasis hg x) (B.toOrthonormalBasis ho)
    L.toLinearMap).trans ?_
  simp only [Current.mapLength,Current.length,Basis.coe_toOrthonormalBasis]
  rfl

end Lengths

open Optical.RegularizedLength (Estimate)

/-- The bound from the estimates for the regularized length of a family U and a derivative D. -/
private theorem estimate_six {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] {U : ∀ x, V x} {D : ∀ x : M, TangentSpace I x →L[ℝ] V x}
    (hE : ∀ a > 0, Estimate I U (fun x v => D x v) a) (z : Diffeomorph I I M X ∞)
    (hΛ : 1 ≤ Λ) (h : Comparable (pullback g z.symm) Λ)
    (hU : eLpNorm (fun x => ‖U x‖) 2 (hg.volumeMeasure b) < ⊤ ∨
      eLpNorm (fun x => ‖U x‖) 4 (hg.volumeMeasure b) < ⊤) :
    eLpNorm (fun x => ‖U x‖) 6 (hg.volumeMeasure b) ≤ ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
      eLpNorm (fun x => covectorLength hg (D x)) 2 (hg.volumeMeasure b) := by
  refine length_six hg z b hΛ h (fun x => norm_nonneg _)
    (fun t ht => (hE t ht).smooth.of_le (by simp)) (fun t ht x => ?_) hU
  obtain ⟨B⟩ := DivCurl.frame_nonempty hg (by simp) x
  rw [CoordinateDensity.differentialLength_frame hg B.property,covectorLength_frame hg B.property]
  simp only [Real.norm_eq_abs,sq_abs]
  exact (hE t ht).length x B.val

section Sections

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle A V] [VectorBundle ℝ A V]
    [ContMDiffVectorBundle ∞ A V I] [IsContMDiffRiemannianBundle I ∞ A V]
    {D : CovariantDerivative I A V} {F : ∀ x, V x}

include z hΛ h in
/-- **Lemma** `st:fm154-1:tensor-six`, for a smooth section of a real metric bundle of finite rank
with a metric connection. The bound is trivial when `DF` is not square integrable. -/
theorem section_six (hD : D.IsMetricCompatible) (hF : ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞ (T% F))
    (hN : eLpNorm (fun x => ‖F x‖) 2 (hg.volumeMeasure b) < ⊤ ∨
      eLpNorm (fun x => ‖F x‖) 4 (hg.volumeMeasure b) < ⊤) :
    eLpNorm (fun x => ‖F x‖) 6 (hg.volumeMeasure b) ≤ ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
      eLpNorm (fun x => covectorLength hg (D F x)) 2 (hg.volumeMeasure b) :=
  estimate_six hg b (fun _ ha => Optical.RegularizedLength.metric hF hD ha) z hΛ h hN

end Sections

include z hΛ h in
/-- The bound for a smooth function with values in a Euclidean space. -/
theorem array_six {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {u : M → A}
    (hu : ContMDiff I 𝓘(ℝ,A) ∞ u) (hN : eLpNorm u 2 (hg.volumeMeasure b) < ⊤ ∨
      eLpNorm u 4 (hg.volumeMeasure b) < ⊤) :
    eLpNorm u 6 (hg.volumeMeasure b) ≤ ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
      eLpNorm (fun x => covectorLength hg (mvfderiv I u x)) 2 (hg.volumeMeasure b) := by
  have hh := estimate_six (V := fun _ => A) hg b (D := fun x => mvfderiv I u x)
    (fun _ ha => Optical.RegularizedLength.trivial hu ha) z hΛ h
  simp only [eLpNorm_norm] at hh
  exact hh hN

include z hΛ h in
/-- The bound for a smooth covariant tensor field with its Levi-Civita derivative. -/
theorem tensor_six {κ : Type*} [Fintype κ] [DecidableEq κ] {e : Basis κ ℝ X} {d : ℕ}
    {F : Tensor.Field X M 0 d} (hF : Tensor.RegularOn e ∞ F univ)
    (hN : eLpNorm (fun x => hg.tensorNorm (F x)) 2 (hg.volumeMeasure b) < ⊤ ∨
      eLpNorm (fun x => hg.tensorNorm (F x)) 4 (hg.volumeMeasure b) < ⊤) :
    eLpNorm (fun x => hg.tensorNorm (F x)) 6 (hg.volumeMeasure b) ≤
      ENNReal.ofReal (S₃ * Λ ^ (3/2:ℝ)) *
        eLpNorm (fun x => hg.tensorNorm (Tensor.covariantDerivative e hg.toSmoothMetric F x)) 2
          (hg.volumeMeasure b) := by
  refine length_six hg z b hΛ h (fun x => Real.sqrt_nonneg _)
    (fun t ht => DivCurl.Recovery.Kato.regular hg hF ht) (fun t ht x => ?_) hN
  rw [differentialLength_eq hg]
  exact DivCurl.Recovery.Kato.derivative hg hF ht x

end Curvature.Elliptic.ReferenceLapse
