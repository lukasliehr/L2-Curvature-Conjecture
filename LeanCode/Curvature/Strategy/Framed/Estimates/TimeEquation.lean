import Curvature.ClassicalLapse.KineticBound.Momentum.Divergence
import Curvature.ReferenceLapse.NormalEquation
import Curvature.Strategy.Framed.Estimates.Rules

/-!
# Equation for the normal-coordinate lapse derivative

Lemma `st:fd154-3:lapse-time-equation`. The momentum constraint removes the derivative of the
second form from the divergence of `2n k(∇n)`, so this divergence is `2k(dn,dn) + 2n⟨k,∇²n⟩`. The
differentiated maximal equation then gives `Δw` with the factor four, at both time faces too.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse.NormalEquation

open ClassicalLapse.Kinetic (Momentum.vector Momentum.component Momentum.smooth Momentum.divergence)
open Harmonic (X laplacian)
open Optical.AngularGeometry (NormalSlab)
open Tensor (ofFormField metricPair)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

section Divergence
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} (hg : IsRiemannian I g) {f : M → ℝ}

/-- The product rule for the divergence. -/
theorem divergence_product {V : ∀ x : M, TangentSpace I x} {x : M} (hf : ContMDiff I ℝ₀ ∞ f)
    (hV : MDifferentiableAt I (I).tangent (T% V) x) :
    hg.divergence (fun x => f x • V x) x = f x * hg.divergence V x + mvfderiv I f x (V x) := by
  haveI : Module.Finite ℝ (TangentSpace I x) := inferInstanceAs (Module.Finite ℝ X)
  have h : (hg.toSmoothMetric.vectorDerivative (f • V) x).toLinearMap =
      (mvfderiv I f x).toLinearMap.smulRight (V x) +
        f x • (hg.toSmoothMetric.vectorDerivative V x).toLinearMap := by
    apply LinearMap.ext
    intro v
    let W : TangentField X M := fun _ => (v : X)
    exact hg.toSmoothMetric.cov_leibniz W hV (hf.mdifferentiable (by simp) x)
  change LinearMap.trace ℝ _ (hg.toSmoothMetric.vectorDerivative (f • V) x).toLinearMap = _
  rw [h,map_add,map_smul,LinearMap.trace_smulRight,smul_eq_mul,add_comm]
  rfl

/-- The momentum current of a symmetric form is `k(∇f)` with the free slot raised. -/
theorem momentum_vector (hs : ∀ q v w, k q v w = k q w v) (hf : ContMDiff I ℝ₀ ∞ f) (x : M) :
    Momentum.vector hg k f x = sharp g k x (gradient I g f x) := by
  letI := tangent_finite I x
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  refine e.val.ext_elem fun i => ?_
  have h₁ : e.val.repr (sharp g k x (gradient I g f x)) i = k x (gradient I g f x) (e.val i) := by
    rw [← e.property.coord]
    exact DFunLike.congr_fun ((hg.toSmoothMetric.invertible x).self_apply_inverse
      (k x (gradient I g f x))) (e.val i)
  have h₂ : gradient I g f x = ∑ j, mvfderiv I f x (e.val j) • e.val j := by
    conv_lhs => rw [← e.val.sum_repr (gradient I g f x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e.property.coord]
    exact congrArg (· • e.val j) (hg.gradient_pairing f x (e.val j))
  rw [Momentum.component,h₁,h₂,map_sum,sum_apply,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0,Tensor.oneForm_component,Bochner.df_apply _ hf,
    Tensor.components_eq_evaluate,ofFormField,Tensor.ofBilinear_apply,map_smul,smul_apply,
    smul_eq_mul,hs]
  rfl

end Divergence

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {D : NormalSlab J X M} {t : ℝ} [IsManifold I ∞ M]

/-- The divergence of `2n k(∇n)` under the momentum constraint. -/
theorem current_divergence (hv : D.Vacuum) (hm : D.Maximal) (ht : t ∈ J.carrier) (x : M) :
    (D.riemannian t ht).divergence (current D t) x =
      2 * second D t x (gradient I (D.h t) (lapse D t) x) (gradient I (D.h t) (lapse D t) x) +
        2 * lapse D t x * metricPair ((D.riemannian t ht).flat x) 0 2
          (ofFormField (second D t) x)
            (Tensor.hessian b₀ (D.riemannian t ht).toSmoothMetric (lapse D t) x) := by
  let hg := D.riemannian t ht
  let V := Momentum.vector hg (second D t) (lapse D t)
  have hn := smooth_lapse (D := D) ht
  have hk := smooth_second (D := D) ht
  have he : current D t = fun x => (2 * lapse D t x) • V x := funext fun y =>
    congrArg ((2 * D.n (t,y)) • ·) (momentum_vector hg (second_symm ht) hn y).symm
  have h₂ : ContMDiff I ℝ₀ ∞ fun x => 2 * lapse D t x := contMDiff_const.mul hn
  have hV : MDifferentiableAt I (I).tangent (T% V) x :=
    ((Momentum.smooth hg hk hn).contMDiffAt (isOpen_univ.mem_nhds (mem_univ x))).mdifferentiableAt
      (by simp)
  have hd : mvfderiv I (fun x => 2 * lapse D t x) x (V x) =
      2 * second D t x (gradient I (D.h t) (lapse D t) x) (gradient I (D.h t) (lapse D t) x) := by
    have h₃ : mvfderiv I (fun x => 2 * lapse D t x) x = (2:ℝ) • mvfderiv I (lapse D t) x :=
      ((hn.mdifferentiable (by simp) x).hasMFDerivAt.const_smul (2:ℝ)).mfderiv
    rw [h₃,smul_apply,smul_eq_mul,← hg.gradient_pairing,hg.symm,
      show V x = _ from momentum_vector hg (second_symm ht) hn x]
    exact congrArg (2 * ·) (DFunLike.congr_fun ((hg.toSmoothMetric.invertible x).self_apply_inverse
      (second D t x (gradient I (D.h t) (lapse D t) x))) _)
  rw [he,divergence_product hg h₂ hV,hd,show hg.divergence V x = _ from
    Momentum.divergence hg hk (second_symm ht) (fun q => second_divergence ht q hv hm) hn x]
  ring

/-- **Lemma** `st:fd154-3:lapse-time-equation` on a maximal vacuum normal product. -/
theorem time_equation (hv : D.Vacuum) (hm : D.Maximal) (ht : t ∈ J.carrier) (x : M) :
    laplacian (D.riemannian t ht) (lapseRate D t) x =
      potential D ht x * lapseRate D t x -
        4 * lapse D t x * metricPair ((D.riemannian t ht).flat x) 0 2 (ofFormField (second D t) x)
          (Tensor.hessian b₀ (D.riemannian t ht).toSmoothMetric (lapse D t) x) +
        2 * lapse D t x ^ 2 * metricPair ((D.riemannian t ht).flat x) 0 2
          (ofFormField (second D t) x) ((D.riemannian t ht).toSmoothMetric.ricciJetTensor 0 x) -
        2 * second D t x (gradient I (D.h t) (lapse D t) x) (gradient I (D.h t) (lapse D t) x) := by
  have h := rate_equation ht x hv hm
  rw [current_divergence hv hm ht x,source,acceleration,map_add,map_neg,map_smul,smul_eq_mul] at h
  change _ = _ + -2 * lapse D t x * _ at h
  linear_combination -h

end Curvature.ReferenceLapse.NormalEquation

namespace Curvature.Optical.Lapse

open Green.LogLapse (K)
open Harmonic (X laplacian)
open ReferenceLapse
open Tensor (metricPair)

local notation "S" => 𝓘(ℝ,X)

/-- **Lemma** `st:fd154-3:lapse-time-equation`. With `w = ∂_t n` in the fixed labels, taken within
the closed interval, `H = ∇²n` and `V = |k|²`, every leaf of the data satisfies
`Δw = Vw - 4n⟨k,H⟩ + 2n²⟨k,Ric(g)⟩ - 2k(dn,dn)`. -/
theorem NormalData.time_equation {s m : ℝ} (D : NormalData s m) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    let hg := D.leaf_riemannian ht
    let n : X → ℝ := fun y => D.n (t,y)
    let w : X → ℝ := fun y => derivWithin (fun r => D.n (r,y)) (Icc 0 s) t
    let dn := gradient S (D.leafMetric t) n x
    laplacian hg w x = K hg (D.leafK t) x ^ 2 * w x -
      4 * n x * metricPair (hg.flat x) 0 2 (D.leafK t x)
        (Tensor.hessian Initial.basis hg.toSmoothMetric n x) +
      2 * n x ^ 2 * metricPair (hg.flat x) 0 2 (D.leafK t x)
        (hg.toSmoothMetric.ricciJetTensor 0 x) -
      2 * NormalEquation.second D.product t x dn dn :=
  NormalEquation.time_equation (D := D.product) (D.product_vacuum D.vacuum)
    (D.product_maximal D.maximal) ht x

end Curvature.Optical.Lapse
