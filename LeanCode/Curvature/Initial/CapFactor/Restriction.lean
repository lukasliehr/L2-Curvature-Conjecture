import Curvature.Initial.CapFactor.Basic

/-!
# Spectral restrictions with positive or negative radial weight
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

open Differentiate (integrand)
open Bounds (Bounded)

variable {v : Amplitude}

/-- A restricted representative supplies an input on exactly the same side. -/
theorem restrict_input {B : Caps} (s : Side B) (f : s.inputs)
    {J : Set Space} (hI : MeasurableSet J) (hS : J ⊆ s.spectral) {m : Space → ℂ}
    (hm : Measurable m) {K : ℝ} (hK : 0 ≤ K) (h : ∀ ξ ∈ s.spectral, ‖m ξ‖ ≤ K) :
    ∃ g : s.inputs, ⇑g.val =ᵐ[volume] J.indicator (fun ξ => m ξ * s.rep f ξ) ∧
      ‖g.val‖ₑ ≤ ENNReal.ofReal K * ‖f.val‖ₑ := by
  let G := J.indicator (fun ξ => m ξ * s.rep f ξ)
  have he : ∀ᵐ ξ ∂volume, ‖G ξ‖ ≤ K * ‖f.val ξ‖ := by
    filter_upwards [s.rep_ae f] with ξ hξ
    by_cases hz : ξ ∈ J
    · simp only [G,indicator_of_mem hz,hξ,norm_mul]
      exact mul_le_mul_of_nonneg_right (h ξ (hS hz)) (norm_nonneg _)
    rw [show G ξ = 0 from indicator_of_notMem hz _,norm_zero]
    exact mul_nonneg hK (norm_nonneg _)
  have hg : MemLp G 2 volume :=
    (Lp.memLp f.val).of_le_mul ((hm.mul (s.rep_measurable f)).indicator hI).aestronglyMeasurable he
  have hb : hg.toLp G ∈ s.inputs := by
    filter_upwards [hg.coeFn_toLp] with ξ hξ hξ'
    exact hξ.trans (indicator_of_notMem (mt (@hS ξ) hξ') _)
  refine ⟨⟨_,hb⟩,hg.coeFn_toLp,?_⟩
  rw [Lp.enorm_toLp]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans_eq (by rw [Lp.enorm_def])

theorem to_cartesian {B : Caps} (s : Side B) (G : Geometry) (hv : Bounded v)
    (f : s.inputs) : normalization • s.T G v f = Differentiate.T G.u v (s.rep f) := by
  rw [s.T_normalized G hv, Differentiate.congr G.u v (s.rep_ae f)]
  funext x
  change normalization • (∫ ξ, Bounds.kernel G.u v (⇑f.val) x ξ) =
    normalization • (∫ ξ, integrand G.u v (⇑f.val) x ξ)
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases he : ξ = 0
  · simp [Bounds.kernel,integrand,he]
  simp only [Bounds.kernel,integrand,he,if_false,smul_eq_mul]
  rw [mul_right_comm]

theorem to_restriction {B : Caps} (s : Side B) (G : Geometry) (hv : Bounded v)
    (g : s.inputs) {h : Space → ℂ} {J : Set Space} (hI : MeasurableSet J)
    (he : ⇑g.val =ᵐ[volume] J.indicator h) :
    normalization • s.T G v g = fun x =>
      ∫ ξ in J, normalization • integrand G.u v h x ξ := by
  rw [to_cartesian s G hv g,Differentiate.congr G.u v ((s.rep_ae g).trans he)]
  funext x
  rw [Differentiate.T,integral_smul,← integral_indicator hI]
  refine congrArg (normalization • ·) (integral_congr_ae (.of_forall fun ξ => ?_))
  by_cases hx : ξ ∈ J
  · simp only [indicator_of_mem hx,integrand]
  simp [indicator_of_notMem hx,integrand]

end Curvature.Initial.CapFactor
