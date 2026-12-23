import Curvature.Coulomb.Data.Frames
import Curvature.Geometry.Bochner
import Curvature.Geometry.Optical.Smooth
import Curvature.Green.LogLapse.Bochner.Regularize
import Curvature.Measure.Divergence
import Mathlib.Algebra.Order.Chebyshev

/-!
# The integrated Bochner identity for tests

First part of `st:coulomb-restart:bochner-lemma`. The external Hessian of a smooth real
function is the lowered derivative of its gradient, so its length and trace are the tensor
norm and the Laplacian of the scalar Bochner identity. Two integrations by parts give
`‖∇²φ‖² = ‖Δφ‖² - ∫ Ric(∇φ,∇φ)` for compactly supported `φ`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Green.LogLapse (P R f f_eq frame_hessian ricci_bound smooth_f)
open DivCurl (frame_nonempty tensorBlock blockNorm)

local notation "I" => 𝓘(ℝ, X)
local notation "ℝ₀" => 𝓘(ℝ, ℝ)
local notation "b₀" => Initial.basis

section Trace

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : BilinearField I M} (hg : IsRiemannian I g)

/-- Cauchy--Schwarz for the trace in an orthonormal frame. -/
theorem trace_length (G : Field M V 2) (x : M) :
    ‖traceForm hg G x‖ ≤ √3 * length hg G x := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  have ht : traceForm hg G x = ∑ j, G x ![e.val j,e.val j] := by
    rw [traceForm,Sequence.Bundle.trace_apply hg e.property]
    refine Finset.sum_congr rfl fun j _ => congrArg (G x) ?_
    funext k
    fin_cases k <;> rfl
  have hl : ∑ j, ‖G x ![e.val j,e.val j]‖ ^ 2 ≤ length hg G x ^ 2 := by
    rw [length,Sequence.Bundle.length_sq hg e.property,DivCurl.sum_tuples_succ]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := Finset.single_le_sum (f := fun a : Fin 1 → Spatial =>
      ‖G x (e.val ∘ Fin.cons j a)‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ fun _ => j)
    refine le_trans (le_of_eq ?_) h
    refine congrArg (fun w => ‖G x w‖ ^ 2) ?_
    funext k
    fin_cases k <;> rfl
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (length_nonneg hg G x))
  rw [ht,mul_pow,Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ (∑ j, ‖G x ![e.val j,e.val j]‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ 3 * ∑ j, ‖G x ![e.val j,e.val j]‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Spatial => ‖G x ![e.val j,e.val j]‖)
      simpa using h
    _ ≤ _ := by gcongr

theorem traceForm_sub (G H : Field M V 2) (x : M) :
    traceForm hg (G - H) x = traceForm hg G x - traceForm hg H x := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  simp only [traceForm,Sequence.Bundle.trace_apply hg e.property]
  rw [← Finset.sum_sub_distrib]
  rfl

end Trace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {w : M → ℝ}

include hg in
theorem differential_lower (w : M → ℝ) : differential w = lower g (gradient I g w) := by
  funext p
  ext v
  exact (hg.toSmoothMetric.gradient_pairing w p (v 0)).symm

section Hessian

variable (hw : ContMDiff I ℝ₀ ∞ w)
include hw

/-- The external Hessian is the lowered derivative of the gradient. -/
theorem cov_differential (p : M) (v : Fin 2 → TangentSpace I p) :
    cov hg.toSmoothMetric (differential w) p v =
      g p (hg.toSmoothMetric.vectorDerivative (gradient I g w) p (v 0)) (v 1) := by
  rw [differential_lower hg]
  exact cov_lower hg (Optical.smooth_gradient hg.toSmoothMetric isOpen_univ hw.contMDiffOn) p v

theorem hessian_block {x : M} (e : DivCurl.Frame hg x) (i j : Spatial) :
    tensorBlock e.val (Tensor.hessian b₀ hg.toSmoothMetric w x) i j =
      cov hg.toSmoothMetric (differential w) x ![e.val i,e.val j] := by
  haveI := tangent_finite I x
  have hh := Green.hessian_tensor hg.toSmoothMetric b₀ isOpen_univ
    (hw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn (mem_univ x)
  rw [hh,cov_differential hg hw,tensorBlock,Matrix.of_apply,Tensor.components_eq_evaluate,
    Tensor.ofFormField,Tensor.ofBilinear_apply]
  rfl

theorem length_hessian (x : M) :
    length hg (cov hg.toSmoothMetric (differential w)) x = P hg w x := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  have hn : P hg w x = blockNorm _ :=
    DivCurl.tensorNorm_block (L := hg.flat x) (b := e.val) (fun i j => e.property i j)
      (Tensor.hessian b₀ hg.toSmoothMetric w x)
  rw [hn,blockNorm,← Real.sqrt_sq (length_nonneg hg _ x),length,
    Sequence.Bundle.length_sq hg e.property,DivCurl.sum_tuples_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Spatial).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs,sq_abs,hessian_block hg hw e]
  refine congrArg (fun v => cov hg.toSmoothMetric (differential w) x v ^ 2) ?_
  funext k
  fin_cases k <;> rfl

theorem trace_differential (x : M) :
    laplacian hg w x = Harmonic.laplacian hg w x := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  rw [frame_hessian hg hw e,laplacian,traceForm,Sequence.Bundle.trace_apply hg e.property]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hessian_block hg hw e]
  refine congrArg (cov hg.toSmoothMetric (differential w) x) ?_
  funext k
  fin_cases k <;> rfl

end Hessian

theorem length_differential_sq (w : M → ℝ) (x : M) :
    length hg (differential w) x ^ 2 = f hg w x := by
  rw [length_gradient,Real.sq_sqrt]
  · rfl
  · change 0 ≤ f hg w x
    rw [f_eq hg]
    exact sq_nonneg _

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The integrated identity, with an integrable Ricci term. -/
theorem bochner_test (φ : Tests M ℝ) :
    Integrable (fun x => hg.ricciValue x (gradient I g φ.val x) (gradient I g φ.val x))
      (volumeMeasure hg) ∧
    ∫ x, length hg (cov hg.toSmoothMetric (differential φ.val)) x ^ 2 ∂volumeMeasure hg =
      ∫ x, laplacian hg φ.val x ^ 2 ∂volumeMeasure hg -
        ∫ x, hg.ricciValue x (gradient I g φ.val x) (gradient I g φ.val x)
          ∂volumeMeasure hg := by
  have hw : ContMDiff I ℝ₀ ∞ φ.val := Tests.smooth φ
  let D := Harmonic.laplacian hg φ.val
  let Z := gradient I g φ.val
  have hD : ContMDiff I ℝ₀ ∞ D := Bochner.smooth_laplace hg.toSmoothMetric hw
  have smoothGrad {u : M → ℝ} (hu : ContMDiff I ℝ₀ ∞ u) :
      ContMDiff I (I).tangent 1 (T% (gradient I g u)) :=
    (contMDiffOn_univ.mp (Optical.smooth_gradient hg.toSmoothMetric isOpen_univ
      hu.contMDiffOn)).of_le
      (by simp)
  have hz {u : M → ℝ} {x : M} (hx : x ∉ tsupport u) : gradient I g u x = 0 := by
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have hd : mvfderiv I u x = 0 :=
      (he.mfderiv_eq («I» := I) (I' := ℝ₀)).trans (mvfderiv_const («I» := I) (0 : ℝ))
    rw [gradient,hd]
    simp
  have hs {u : M → ℝ} (hu : tsupport u ⊆ tsupport φ.val) :
      IsCompact (vectorSupport (gradient I g u)) :=
    (Tests.compact φ).of_isClosed_subset isClosed_closure (closure_minimal
      (fun x hx => hu (by_contra fun h => hx (hz h))) (isClosed_tsupport _))
  have hE : ContMDiff I ℝ₀ ∞ (f hg φ.val) := smooth_f hg hw
  have hfs : tsupport (f hg φ.val) ⊆ tsupport φ.val := closure_minimal
    (fun x hx => by_contra fun h => hx (by simp [f,hz h])) (isClosed_tsupport _)
  have hd (x : M) (v : TangentSpace I x) : mvfderiv I (fun _ : M => (1:ℝ)) x v = 0 := by
    simp [mvfderiv,mfderiv_const]
  let L := hg.divergence (gradient I g (f hg φ.val))
  let J := fun x => mvfderiv I D x (Z x)
  have H₁ : Integrable L (volumeMeasure hg) ∧ ∫ x, L x ∂volumeMeasure hg = 0 := by
    have h := hg.toSmoothMetric.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ)
      (φ := fun _ => 1) (smoothGrad hE) contMDiff_const
      ((hs hfs).of_isClosed_subset ((isClosed_tsupport _).inter isClosed_closure)
        inter_subset_right)
    simp only [one_mul,hd,integral_zero,neg_zero] at h
    exact ⟨h.1,h.2.2⟩
  have H₂ : Integrable J (volumeMeasure hg) ∧
      ∫ x, D x * D x ∂volumeMeasure hg = -∫ x, J x ∂volumeMeasure hg := by
    have h := hg.toSmoothMetric.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ)
      (smoothGrad hw) (hD.of_le (by simp))
      ((hs Subset.rfl).of_isClosed_subset ((isClosed_tsupport _).inter isClosed_closure)
        inter_subset_right)
    exact ⟨h.2.1,h.2.2⟩
  have ht := test_mem hg φ
  have hP : Integrable (fun x => length hg (cov hg.toSmoothMetric (differential φ.val)) x ^ 2)
      (volumeMeasure hg) := ht.hessian.memLp.integrable_sq
  let Q := fun x => length hg (cov hg.toSmoothMetric (differential φ.val)) x ^ 2
  have hb (x : M) : hg.ricciValue x (Z x) (Z x) = (1/2:ℝ) * L x - Q x - J x := by
    have H := hg.bochner_energy hw b₀ x
    have he : Q x = P hg φ.val x ^ 2 := congrArg (· ^ 2) (length_hessian hg hw x)
    rw [he]
    change (1/2:ℝ) * L x = P hg φ.val x ^ 2 + J x + hg.ricciValue x (Z x) (Z x) at H
    linarith only [H]
  have hi := H₁.1.const_mul (1/2:ℝ)
  refine ⟨((hi.sub hP).sub H₂.1).congr (.of_forall fun x => (hb x).symm),?_⟩
  have hR : ∫ x, hg.ricciValue x (Z x) (Z x) ∂volumeMeasure hg =
      (1/2:ℝ) * ∫ x, L x ∂volumeMeasure hg - ∫ x, Q x ∂volumeMeasure hg -
        ∫ x, J x ∂volumeMeasure hg := by
    rw [integral_congr_ae (.of_forall hb),integral_sub
      (f := fun x => (1/2:ℝ) * L x - Q x) (hi.sub hP) H₂.1,integral_sub (g := Q) hi hP,
      integral_const_mul]
  have hl : ∫ x, laplacian hg φ.val x ^ 2 ∂volumeMeasure hg = -∫ x, J x ∂volumeMeasure hg := by
    rw [← H₂.2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change laplacian hg φ.val x ^ 2 = D x * D x
    rw [trace_differential hg hw]
    exact sq _
  rw [hl]
  change ∫ x, Q x ∂volumeMeasure hg =
    _ - ∫ x, hg.ricciValue x (Z x) (Z x) ∂volumeMeasure hg
  rw [hR,H₁.2]
  ring

end Curvature.Coulomb
