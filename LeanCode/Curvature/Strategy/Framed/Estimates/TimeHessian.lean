import Curvature.ClassicalLapse.MetricComparison.General
import Curvature.Elliptic.ReferenceLapse.Quotient
import Curvature.LeafHessian.Result
import Curvature.Strategy.Framed.Estimates.LeafFrame
import Curvature.Strategy.Framed.Estimates.Low
import Curvature.Strategy.Framed.Estimates.TimeEquation

/-!
# Critical Hessian of the normal lapse derivative

Lemma `st:fd154-3:time-lapse-hessian`. The equation for `w = ∂_t n` bounds `Δw` quadratically in
`L^(3/2)` by Hölder's inequality with `(3,6,6)`, `(6,2)` and `(6,4,4)`. The leaf Hessian theorem
bounds `∇²w`, and the quotient estimate passes to `Tn = w/n`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Elliptic.ReferenceLapse (gradientLength hessianLength)
open Green (covectorLength)
open Green.LogLapse (K P R continuous_K continuous_R)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (HessianData Tolerances hessianCost hessianCost_ge_one)
open ReferenceLapse.NormalEquation (lapse lapseRate second smooth_lapse smooth_rate smooth_second)

local notation "S" => 𝓘(ℝ,X)

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ}

/-- The sum assumed in `st:fd154-3:time-lapse-hessian` on one leaf. -/
def timeInput (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  let n : X → ℝ := fun x => B.n (t,x)
  eLpNorm (K hg (B.leafK t)) 3 μ + eLpNorm (K hg (B.leafK t)) 6 μ + eLpNorm (R hg) 2 μ +
    eLpNorm (P hg n) 2 μ + eLpNorm (hg.differentialNorm n) 4 μ +
    eLpNorm (hg.differentialNorm n) 6 μ + eLpNorm (B.rate t) 6 μ +
    eLpNorm (hg.differentialNorm (B.rate t)) 2 μ

end Framed

section Leaf
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g) {f : M → ℝ}

/-- The gradient length of the quotient estimate is the length of the differential. -/
theorem gradientLength_differential (hf : ContMDiff S 𝓘(ℝ,ℝ) ∞ f) :
    gradientLength hg f = hg.differentialNorm f := funext fun x => by
  have h : gradientLength hg f x ^ 2 = hg.differentialNorm f x ^ 2 :=
    (Bochner.df_norm hg hf Initial.basis x).trans (Green.LogLapse.f_eq hg f x)
  rw [← Real.sqrt_sq (Elliptic.ReferenceLapse.gradientLength_nonneg hg f x),h,
    Real.sqrt_sq (hg.differentialNorm_nonneg f x)]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- A smooth function on a leaf with a real bound of its differential in `L^p`. -/
theorem differential_memLp (hf : ContMDiff S 𝓘(ℝ,ℝ) ∞ f) {p : ℝ≥0∞} {a : ℝ}
    (h : eLpNorm (hg.differentialNorm f) p (volumeMeasure hg) ≤ ENNReal.ofReal a) :
    MemLp (covectorLength g (mvfderiv S f)) p (volumeMeasure hg) := by
  rw [LeafHessian.length_differential hg]
  exact ⟨(hg.continuous_differentialNorm (hf.of_le (by simp))).aestronglyMeasurable,
    h.trans_lt ENNReal.ofReal_lt_top⟩

end Leaf

namespace NormalData

variable {s m : ℝ} (D : NormalData s m) {t : ℝ} (ht : t ∈ Icc 0 s)

/-- The pointwise bound of the source in the equation for the rate, where `n ≤ 1`. -/
theorem rate_source_le (x : X) (hn : D.n (t,x) ≤ 1) :
    |laplacian (D.leaf_riemannian ht) (D.rate t) x| ≤
      K (D.leaf_riemannian ht) (D.leafK t) x * K (D.leaf_riemannian ht) (D.leafK t) x *
          |D.rate t x| +
        4 * (K (D.leaf_riemannian ht) (D.leafK t) x *
          P (D.leaf_riemannian ht) (fun y => D.n (t,y)) x) +
        2 * (K (D.leaf_riemannian ht) (D.leafK t) x * R (D.leaf_riemannian ht) x) +
        2 * (K (D.leaf_riemannian ht) (D.leafK t) x *
          ((D.leaf_riemannian ht).differentialNorm (fun y => D.n (t,y)) x *
            (D.leaf_riemannian ht).differentialNorm (fun y => D.n (t,y)) x)) := by
  have hn₀ : 0 < D.n (t,x) := D.n_pos ⟨ht,mem_univ _⟩
  have h := D.time_equation ht x
  set hg := D.leaf_riemannian ht with hhg
  have h₁ := hg.abs_tensorPair_le (D.leafK t x)
    (Tensor.hessian Initial.basis hg.toSmoothMetric (fun y => D.n (t,y)) x)
  have h₂ := hg.abs_tensorPair_le (D.leafK t x) (hg.toSmoothMetric.ricciJetTensor 0 x)
  have h₃ := ClassicalLapse.quadratic_bound hg (second D.product t) x
    (gradient S (D.leafMetric t) (fun y => D.n (t,y)) x)
  rw [show D.leafMetric t x (gradient S (D.leafMetric t) (fun y => D.n (t,y)) x)
    (gradient S (D.leafMetric t) (fun y => D.n (t,y)) x) =
      hg.differentialNorm (fun y => D.n (t,y)) x ^ 2 from Green.LogLapse.f_eq hg _ x,sq] at h₃
  have hk : 0 ≤ K hg (D.leafK t) x := Real.sqrt_nonneg _
  have hp : 0 ≤ P hg (fun y => D.n (t,y)) x := Real.sqrt_nonneg _
  have hr : 0 ≤ R hg x := Real.sqrt_nonneg _
  have e₁ : |4 * D.n (t,x) * Tensor.metricPair (hg.flat x) 0 2 (D.leafK t x)
      (Tensor.hessian Initial.basis hg.toSmoothMetric (fun y => D.n (t,y)) x)| ≤
        4 * (K hg (D.leafK t) x * P hg (fun y => D.n (t,y)) x) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * D.n (t,x))]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by norm_num)
  have e₂ : |2 * D.n (t,x) ^ 2 * Tensor.metricPair (hg.flat x) 0 2 (D.leafK t x)
      (hg.toSmoothMetric.ricciJetTensor 0 x)| ≤ 2 * (K hg (D.leafK t) x * R hg x) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * D.n (t,x) ^ 2)]
    exact mul_le_mul (by nlinarith) h₂ (abs_nonneg _) (by norm_num)
  have e₃ : |2 * second D.product t x (gradient S (D.leafMetric t) (fun y => D.n (t,y)) x)
      (gradient S (D.leafMetric t) (fun y => D.n (t,y)) x)| ≤
        2 * (K hg (D.leafK t) x * (hg.differentialNorm (fun y => D.n (t,y)) x *
          hg.differentialNorm (fun y => D.n (t,y)) x)) := by
    rw [abs_mul,abs_two]
    exact mul_le_mul_of_nonneg_left h₃ zero_le_two
  have e₄ : |K hg (D.leafK t) x ^ 2 * D.rate t x| =
      K hg (D.leafK t) x * K hg (D.leafK t) x * |D.rate t x| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),sq]
  change laplacian hg (D.rate t) x = K hg (D.leafK t) x ^ 2 * D.rate t x - _ + _ - _ at h
  rw [h]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add e₄.le e₁)) e₂)) e₃)

end NormalData

/-- **Lemma** `st:fd154-3:time-lapse-hessian`. The constant depends only on A, R and `K_ℓ`, and is
chosen before the admissible family, its tolerances and the data. The leaf carries the Hessian data
for the spatial frame of the data in any global chart, and `Tn = n⁻¹ ∂_t n`. -/
theorem time_lapse_hessian {A R₀ Kₗ : ℝ} (hA : 1 ≤ A) (_ : 1 ≤ R₀) (hK : 1 ≤ Kₗ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
      ∀ {s m : ℝ} (D : NormalData s m), m ≤ 1 → ∀ {t : ℝ} (ht : t ∈ Icc 0 s)
        (z : Diffeomorph S S X X ∞),
        HessianData z (D.leafBasis ht) (D.leaf_riemannian ht) R₀ Kₗ γ β →
        (∀ x, 1/2 ≤ D.n (t,x) ∧ D.n (t,x) ≤ 1) → D.timeInput ht ≤ ENNReal.ofReal (A*m) →
          eLpNorm (P (D.leaf_riemannian ht) fun x => D.dT D.n (t,x)) (3/2)
            (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (C*m) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hH := hessianCost_ge_one (zero_le_one.trans hK)
  have hH₀ : 0 ≤ hessianCost Kₗ := zero_le_one.trans hH
  refine ⟨2 * hessianCost Kₗ * (A + 6*A^2 + 3*A^3) + 12*A^2 + 16*A^3,?_,
    fun N γ β hT {s m} D hm {t} ht z hd hn h => ?_⟩
  · have h₁ : 1 ≤ A + 6*A^2 + 3*A^3 := by nlinarith [sq_nonneg A,pow_nonneg hA₀ 3]
    nlinarith [sq_nonneg A,pow_nonneg hA₀ 3,mul_le_mul hH h₁ zero_le_one hH₀]
  have hm₀ := D.size.le
  set a := A*m with ha'
  have ha : 0 ≤ a := mul_nonneg hA₀ hm₀
  obtain ⟨h,i₈⟩ := split_le h
  obtain ⟨h,i₇⟩ := split_le h
  obtain ⟨h,i₆⟩ := split_le h
  obtain ⟨h,i₅⟩ := split_le h
  obtain ⟨h,i₄⟩ := split_le h
  obtain ⟨h,i₃⟩ := split_le h
  obtain ⟨i₁,i₂⟩ := split_le h
  have hw : ContMDiff S 𝓘(ℝ,ℝ) ∞ (D.rate t) := smooth_rate (D := D.product) ht
  have hl : ContMDiff S 𝓘(ℝ,ℝ) ∞ fun x : X => D.n (t,x) := smooth_lapse (D := D.product) ht
  have hk := (continuous_K (D.leaf_riemannian ht)
    (smooth_second (D := D.product) ht)).aestronglyMeasurable
      (μ := volumeMeasure (D.leaf_riemannian ht))
  have hdl := ((D.leaf_riemannian ht).continuous_differentialNorm
    (hl.of_le (by simp))).aestronglyMeasurable (μ := volumeMeasure (D.leaf_riemannian ht))
  have b₁ : NormBound _ 3 (K (D.leaf_riemannian ht) (D.leafK t)) a := ⟨hk,ha,i₁⟩
  have b₂ : NormBound _ 6 (K (D.leaf_riemannian ht) (D.leafK t)) a := ⟨hk,ha,i₂⟩
  have b₃ : NormBound _ 2 (R (D.leaf_riemannian ht)) a :=
    ⟨(continuous_R (D.leaf_riemannian ht)).aestronglyMeasurable,ha,i₃⟩
  have b₄ : NormBound _ 2 (P (D.leaf_riemannian ht) fun x => D.n (t,x)) a :=
    ⟨(Elliptic.ReferenceLapse.hessianLength_continuous (D.leaf_riemannian ht)
      hl).aestronglyMeasurable,ha,i₄⟩
  have b₅ : NormBound _ 4 ((D.leaf_riemannian ht).differentialNorm fun x => D.n (t,x)) a :=
    ⟨hdl,ha,i₅⟩
  have b₇ : NormBound (volumeMeasure (D.leaf_riemannian ht)) 6 (fun x => |D.rate t x|) a :=
    ⟨hw.continuous.abs.aestronglyMeasurable,ha,by
      rw [show (fun x => |D.rate t x|) = fun x => ‖D.rate t x‖ from rfl,eLpNorm_norm]
      exact i₇⟩
  have h₁ : (1:ℝ≥0∞) ≤ 3/2 := one_le_three_halves
  have he : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ := (add_comm _ _).trans holder_six_three
  have q₁ := ((((((b₁.mul b₂ he).mul b₇ holder_two_six).add
    ((b₂.mul b₄ holder_six_two).scale (c := 4) (by norm_num)) h₁).add
      ((b₂.mul b₃ holder_six_two).scale zero_le_two) h₁)).add
        ((b₂.mul (b₅.mul b₅ holder_four_four) holder_six_two).scale zero_le_two) h₁).bound
          fun x => D.rate_source_le ht x (hn x).2
  have q₂ : eLpNorm (P (D.leaf_riemannian ht) (D.rate t)) (3/2)
      (volumeMeasure (D.leaf_riemannian ht)) ≤
        ENNReal.ofReal (hessianCost Kₗ * (6*a^2 + 3*a^3 + a)) := by
    have E := (LeafHessian.hessian_estimates z (D.leafBasis ht) (D.leaf_riemannian ht) hT hd
      hw).1 (differential_memLp (D.leaf_riemannian ht) hw i₈)
    rw [LeafHessian.length_differential (D.leaf_riemannian ht)] at E
    refine (le_add_self.trans E).trans ?_
    rw [ENNReal.ofReal_mul hH₀]
    refine mul_le_mul_right (add_le_ofReal (by positivity) ha (q₁.trans_eq ?_) i₈) _
    congr 1
    ring
  have q₃ := Elliptic.ReferenceLapse.hessian_quotient (D.leaf_riemannian ht)
    (EuclideanSpace.basisFun (Fin 3) ℝ) hl hw fun x => (hn x).1
  rw [gradientLength_differential (D.leaf_riemannian ht) hl,
    gradientLength_differential (D.leaf_riemannian ht) hw] at q₃
  have hT' : (fun x : X => D.dT D.n (t,x)) = D.rate t / fun x => D.n (t,x) :=
    funext (D.dT_lapse ht)
  rw [hT']
  refine q₃.trans ?_
  have two : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have m₁ : 0 ≤ hessianCost Kₗ * (6*a^2 + 3*a^3 + a) := mul_nonneg hH₀ (by positivity)
  have pr {x y : ℝ≥0∞} {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hx : x ≤ ENNReal.ofReal u)
      (hy : y ≤ ENNReal.ofReal v) : ENNReal.ofReal c * (x * y) ≤ ENNReal.ofReal (c * (u * v)) := by
    rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hu]
    exact mul_le_mul_right (mul_le_mul' hx hy) _
  have s₁ : 2 * eLpNorm (P (D.leaf_riemannian ht) (D.rate t)) (3/2)
      (volumeMeasure (D.leaf_riemannian ht)) ≤
        ENNReal.ofReal (2 * (hessianCost Kₗ * (6*a^2 + 3*a^3 + a))) := by
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    exact mul_le_mul_right q₂ _
  have s₂ := pr (c := 8) (by norm_num) ha i₆ i₈
  have s₃ := pr (c := 4) (by norm_num) ha i₇ i₄
  have s₄ := pr (c := 16) (by norm_num) ha i₇ ((pow_le_pow_left' i₅ 2).trans_eq
    (ENNReal.ofReal_pow ha 2).symm)
  rw [ENNReal.ofReal_ofNat] at s₂ s₃ s₄
  refine (add_le_ofReal (by positivity) (by positivity) (add_le_ofReal (by positivity)
    (by positivity) (add_le_ofReal (by positivity) (by positivity) s₁ s₂) s₃) s₄).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hm₂ : m^2 ≤ m := pow_le_of_le_one hm₀ hm two_ne_zero
  have hm₃ : m^3 ≤ m := pow_le_of_le_one hm₀ hm three_ne_zero
  have c₂ : a^2 ≤ A^2*m := by
    rw [ha',mul_pow]
    exact mul_le_mul_of_nonneg_left hm₂ (sq_nonneg A)
  have c₃ : a^3 ≤ A^3*m := by
    rw [ha',mul_pow]
    exact mul_le_mul_of_nonneg_left hm₃ (pow_nonneg hA₀ 3)
  have c₄ : hessianCost Kₗ * (6*a^2 + 3*a^3 + a) ≤
      hessianCost Kₗ * (A + 6*A^2 + 3*A^3) * m := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hH₀
    have h₂ : (A + 6*A^2 + 3*A^3) * m = a + 6*(A^2*m) + 3*(A^3*m) := by
      rw [ha']
      ring
    rw [h₂]
    linarith only [c₂,c₃]
  have c₅ : a * a^2 = a^3 := by ring
  have c₆ : a * a = a^2 := by ring
  rw [c₅,c₆]
  linarith only [c₂,c₃,c₄]

end Curvature.Optical.Lapse
