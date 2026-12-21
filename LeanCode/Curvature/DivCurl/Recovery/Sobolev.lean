import Curvature.DivCurl.Recovery.Sobolev.Approximation
import Curvature.DivCurl.Recovery.Sobolev.Kato
import Curvature.Harmonic.TensorNorm

/-!
# Completed Sobolev estimates for spatial tensor fields

For `st:a21-intrinsic-recovery:bounds`, regularize the scalar length
and use the metric derivative in every covariant slot. The two sixth
norm bounds have different lower order inputs. In particular the
second form need only have a finite fourth norm. The cutoff estimate
keeps the weight on the derivative, as required before absorption.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence.ControlledCover
open Harmonic (X)
open DivCurl.Recovery

universe u k
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ X}
    {d : ℕ} {F : Tensor.Field X M 0 d}

private theorem tensor_approximation (hg : IsRiemannian I g) (hF : Tensor.RegularOn b ∞ F univ) :
    ∃ a : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) 1 (a n)) ∧
      (∀ n x, a n x ∈ Icc 0 (hg.tensorNorm (F x))) ∧
      (∀ n x, hg.differentialNorm (a n) x ≤
        hg.tensorNorm (Tensor.covariantDerivative b hg.toSmoothMetric F x)) ∧
      ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (hg.tensorNorm (F x))) := by
  let f := fun x => hg.tensorNorm (F x)
  have hn (x) : 0 ≤ f x := Real.sqrt_nonneg _
  refine ⟨fun n => Kato.regularize f (1 / (n+1:ℝ)),fun n => Kato.regular hg hF (by positivity),
    fun n x => Kato.range (by positivity) (hn x),
    fun n => Kato.derivative hg hF (by positivity),fun x => Kato.limit (hn x)⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {r S N : ℝ} {κ : Type k} {p : κ → M}
    (h : ControlledCover.{u,0,0,k} hg r S N p)
    (hF : Tensor.RegularOn b ∞ F univ)
include h hF

theorem tensor_six :
    let D := Tensor.covariantDerivative b hg.toSmoothMetric F
    let C := ENNReal.ofReal S * ENNReal.ofReal (Real.sqrt N)
    hg.tensorLp b₀ 6 univ F ≤ C *
      (hg.tensorLp b₀ 2 univ D + ENNReal.ofReal r⁻¹ * hg.tensorLp b₀ 2 univ F) ∧
    hg.tensorLp b₀ 6 univ F ≤ C *
      (hg.tensorLp b₀ 2 univ D + ENNReal.ofReal (r ^ (-(1/4:ℝ))) * hg.tensorLp b₀ 4 univ F) := by
  obtain ⟨a,ha,hb,hd,hl⟩ := tensor_approximation hg hF
  simp only [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  exact (sobolev_limit h ha hb hd hl).1

theorem tensor_pointwise (x : M) :
    let D := Tensor.covariantDerivative b hg.toSmoothMetric F
    ENNReal.ofReal (hg.tensorNorm (F x)) ≤ ENNReal.ofReal S * (
      ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.tensorLp b₀ 6 univ F +
      ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.tensorLp b₀ 6 univ D) := by
  obtain ⟨a,ha,hb,hd,hl⟩ := tensor_approximation hg hF
  simp only [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  exact (sobolev_limit h ha hb hd hl).2 x

theorem tensor_sup :
    let D := Tensor.covariantDerivative b hg.toSmoothMetric F
    let A := ENNReal.ofReal S * (
      ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.tensorLp b₀ 6 univ F +
      ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.tensorLp b₀ 6 univ D)
    (⨆ x, ENNReal.ofReal (hg.tensorNorm (F x))) ≤ A ∧ hg.tensorLp b₀ ⊤ univ F ≤ A := by
  intro D A
  refine ⟨iSup_le (h.tensor_pointwise hF),?_⟩
  rw [IsRiemannian.tensorLp,hg.scalarLp_univ,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le A (.of_forall fun x => ?_)
  change ‖hg.tensorNorm (F x)‖ₑ ≤ A
  rw [Real.enorm_of_nonneg (show 0 ≤ hg.tensorNorm (F x) from Real.sqrt_nonneg _)]
  exact h.tensor_pointwise hF x

theorem tensor_cutoff_six {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) 1 χ)
    (hb : ∀ x, χ x ∈ Icc 0 1) (hd : ∀ x, hg.differentialNorm χ x ≤ 1) :
    let D := Tensor.covariantDerivative b hg.toSmoothMetric F
    let C := ENNReal.ofReal S * ENNReal.ofReal (Real.sqrt N)
    eLpNorm (χ * (fun x => hg.tensorNorm (F x))) 6 (hg.spatialVolume b₀) ≤ C *
      (eLpNorm (χ * (fun x => hg.tensorNorm (D x))) 2 (hg.spatialVolume b₀) +
        (1 + ENNReal.ofReal r⁻¹) * hg.tensorLp b₀ 2 univ F) := by
  intro D C
  let f := fun x => hg.tensorNorm (F x)
  let dF := fun x => hg.tensorNorm (D x)
  let μ := hg.spatialVolume b₀
  obtain ⟨a,ha,hb',hd',hl⟩ := tensor_approximation hg hF
  have hr (n) : ContMDiff I 𝓘(ℝ) 1 (χ * a n) := hχ.mul (ha n)
  have hv (n x) : (χ * a n) x ∈ Icc 0 (f x) :=
    ⟨mul_nonneg (hb x).1 (hb' n x).1,
      (mul_le_of_le_one_left (hb' n x).1 (hb x).2).trans (hb' n x).2⟩
  have hw (n x) : hg.differentialNorm (χ * a n) x ≤ (χ * dF + f) x :=
    (cutoff_differential_le hχ (ha n) x (hb x).1 (hb' n x).1 (hd x)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hd' n x) (hb x).1) (hb' n x).2)
  have ht (x) : Tendsto (fun n => (χ * a n) x) atTop (𝓝 ((χ * f) x)) :=
    (hl x).const_mul (χ x)
  have hf : Measurable (α := hg.spatialSpace b₀) f :=
    hg.spatialVolume_measurable b₀ (continuousOn_univ.mp (hg.tensorNorm_regularOn hF)).measurable
  have hD : Measurable (α := hg.spatialSpace b₀) dF :=
    hg.spatialVolume_measurable b₀ (continuousOn_univ.mp (hg.tensorNorm_regularOn
      (Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF))).measurable
  have hm := hg.spatialVolume_measurable b₀ hχ.continuous.measurable
  have hsum : eLpNorm (χ * dF + f) 2 μ ≤ eLpNorm (χ * dF) 2 μ + eLpNorm f 2 μ :=
    eLpNorm_add_le (hm.mul hD).aestronglyMeasurable hf.aestronglyMeasurable (by norm_num)
  refine (sobolev_limit h hr hv hw ht).1.1.trans ?_
  rw [IsRiemannian.tensorLp,hg.scalarLp_univ,add_mul,one_mul,← add_assoc]
  exact mul_le_mul_right (add_le_add hsum le_rfl) _

end Curvature.Sequence.ControlledCover
