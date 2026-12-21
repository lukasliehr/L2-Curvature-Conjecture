import Curvature.DivCurl.Recovery.Sobolev.Line
import Curvature.DivCurl.CompletedVolume

/-!
# Scalar limit on a controlled cover

For `st:a21-intrinsic-recovery:bounds`, apply the two sixth-norm
inequalities and the pointwise inequality to smooth approximations
with fixed majorants for the function and its differential. Use lower
semicontinuity on the completed volume, with no global integrability
hypotheses on the majorants.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.DivCurl.Recovery
open Harmonic (X)

universe u k
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

theorem cutoff_differential_le {χ f : M → ℝ} (hχ : ContMDiff I R 1 χ)
    (hf : ContMDiff I R 1 f) (x : M) (hc : 0 ≤ χ x) (hb : 0 ≤ f x)
    (hd : hg.differentialNorm χ x ≤ 1) :
    hg.differentialNorm (χ * f) x ≤ χ x * hg.differentialNorm f x + f x := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
  have hn := hg.differentialNorm_nonneg f x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h (a : M → ℝ) : ‖mvfderiv I a x v‖ ≤ hg.differentialNorm a x * ‖v‖ := by
    have hh := (mfderiv I R a x).le_opNorm v
    rw [norm_tangentSpace_vectorSpace] at hh
    exact hh
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv I (χ * f) x v‖ ≤ _
  rw [mvfderiv_mul (hχ.mdifferentiable one_ne_zero x) (hf.mdifferentiable one_ne_zero x),add_apply,
    smul_apply,smul_apply,add_mul,mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hc,Real.norm_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) hc)
    (mul_le_mul_of_nonneg_left ((h _).trans (mul_le_of_le_one_left (norm_nonneg _) hd)) hb)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {r S N : ℝ} {κ : Type k} {p : κ → M}
    (h : Sequence.ControlledCover.{u,0,0,k} hg r S N p)
include h

theorem sobolev_limit {f F G : M → ℝ} {a : ℕ → M → ℝ}
    (ha : ∀ n, ContMDiff I R 1 (a n))
    (hb : ∀ n x, a n x ∈ Icc 0 (F x))
    (hd : ∀ n x, hg.differentialNorm (a n) x ≤ G x)
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    let μ := hg.spatialVolume b₀
    let C := ENNReal.ofReal S * ENNReal.ofReal (Real.sqrt N)
    (eLpNorm f 6 μ ≤ C * (eLpNorm G 2 μ + ENNReal.ofReal r⁻¹ * eLpNorm F 2 μ) ∧
     eLpNorm f 6 μ ≤ C * (eLpNorm G 2 μ + ENNReal.ofReal (r ^ (-(1/4:ℝ))) * eLpNorm F 4 μ)) ∧
    ∀ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal S * (
      ENNReal.ofReal (r ^ (-(1/2:ℝ))) * eLpNorm F 6 μ +
      ENNReal.ofReal (r ^ (1/2:ℝ)) * eLpNorm G 6 μ) := by
  intro μ C
  let Z (n : ℕ) : ∀ x, Bundle.Trivial M ℝ x := fun x => a n x
  have hZ (n) : (fun x => ‖Z n x‖) = a n := funext fun x => Real.norm_of_nonneg (hb n x).1
  have hD (n) : Green.derivativeLength hg Line.connection (Z n) = hg.differentialNorm (a n) :=
    funext (Line.length hg (a n))
  have hs (n) := h.global_six (Z := Z n) Line.smooth Line.compatible (Line.section_regular (ha n))
  have hp (n) := h.global_pointwise (Z := Z n) Line.smooth Line.compatible
    (Line.section_regular (ha n))
  simp only [hZ,hD,IsRiemannian.scalarLp_univ] at hs hp
  have h₁ (n) (q : ℝ≥0∞) : eLpNorm (a n) q μ ≤ eLpNorm F q μ :=
    eLpNorm_mono fun x => by
      rw [Real.norm_of_nonneg (hb n x).1]
      exact (hb n x).2.trans (le_abs_self _)
  have h₂ (n) (q : ℝ≥0∞) : eLpNorm (hg.differentialNorm (a n)) q μ ≤ eLpNorm G q μ :=
    eLpNorm_mono fun x => by
      rw [Real.norm_of_nonneg (hg.differentialNorm_nonneg _ _)]
      exact (hd n x).trans (le_abs_self _)
  have hm (n) : Measurable (α := hg.spatialSpace b₀) (a n) :=
    hg.spatialVolume_measurable b₀ (ha n).continuous.measurable
  have hu {A : ℝ≥0∞} (hA : ∀ n, eLpNorm (a n) 6 μ ≤ A) : eLpNorm f 6 μ ≤ A :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hm n).aestronglyMeasurable)
      f (.of_forall hl)).trans (liminf_le_of_frequently_le (Eventually.of_forall hA).frequently)
  refine ⟨⟨hu fun n => (hs n).1.trans ?_,hu fun n => (hs n).2.trans ?_⟩,fun x => ?_⟩
  · exact mul_le_mul_right (add_le_add (h₂ n _) (mul_le_mul_right (h₁ n _) _)) _
  · exact mul_le_mul_right (add_le_add (h₂ n _) (mul_le_mul_right (h₁ n _) _)) _
  · refine le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hl x)) fun n => ?_
    have he : ‖Z n x‖ₑ = ENNReal.ofReal (a n x) := Real.enorm_of_nonneg (hb n x).1
    exact he.ge.trans ((hp n x).trans (mul_le_mul_right (add_le_add
      (mul_le_mul_right (h₁ n _) _) (mul_le_mul_right (h₂ n _) _)) _))

end Curvature.DivCurl.Recovery
