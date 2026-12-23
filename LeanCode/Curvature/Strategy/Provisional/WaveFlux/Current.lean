import Curvature.Atoms.Setting.Tests
import Curvature.Measure.Coarea.Signed
import Curvature.Optical.HessianProjection.Divergence
import Curvature.Optical.ShortNull.Ambient

/-!
# The divergence of the scalar energy current

For `st:fd152-2:wave-flux`. In a framed setting the current `J^μ = -Q^{μν}T_ν` of a smooth scalar f
is `J = -(Tf)∇f + ½g(∇f,∇f)T`. By the product rule, the compatibility of the metric and the symmetry
of the Hessian its divergence is `-(□f Tf + ½Q^{μν}π_{μν})`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional.WaveFlux

open Atoms (stress bulk contraction deformation)
open Connection (Setting sign)
open Optical.HessianProjection (divergence_add divergence_smul)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (f : M → ℝ) (p : M)

/-- The current `J^μ = -Q^{μν}T_ν`, that is `J = -(Tf)∇f + ½g(∇f,∇f)T`. -/
def current (p : M) : TangentSpace I p :=
  (-C.T f p) • gradient I g f p +
    ((1/2) * g p (gradient I g f p) (gradient I g f p)) • C.e 0 p

/-- `g(J,v) = -Q(T,v)`. -/
theorem current_pair (v : TangentSpace I p) :
    g p (current C f p) v = -stress (g := g) f p (C.e 0 p) v := by
  rw [Atoms.stress_apply,current,map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,
    C.metric.toSmoothMetric.gradient_pairing,smul_eq_mul,smul_eq_mul]
  change -(mvfderiv I f p (C.e 0 p)) * _ + _ = _
  ring

/-- The trace of an endomorphism in the adapted frame. -/
theorem trace_frame (L : TangentSpace I p →L[ℝ] TangentSpace I p) :
    LinearMap.trace ℝ _ L.toLinearMap = ∑ i : Fin 4, sign i * g p (L (C.e i p)) (C.e i p) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (C.frame p),Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact C.coord p _ i

/-- `½Q^{αγ}π_{αγ} = g(D_{∇f}T,∇f) - ½g(∇f,∇f) Div T`. -/
theorem contraction_eq : (1/2) * contraction C f p =
    g p (C.metric.vectorDerivative (C.e 0) p (gradient I g f p)) (gradient I g f p) -
      (1/2) * g p (gradient I g f p) (gradient I g f p) *
        Current.divergence C.metric.toSmoothMetric (C.e 0) p := by
  let A : TangentSpace I p →L[ℝ] TangentSpace I p := C.metric.vectorDerivative (C.e 0) p
  let G : TangentSpace I p := gradient I g f p
  let Q : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ := stress (g := g) f p
  have hd (i k : Fin 4) : deformation C p (C.e i p) (C.e k p) =
      g p (A (C.e i p)) (C.e k p) + g p (A (C.e k p)) (C.e i p) := by
    rw [Atoms.deformation_apply,← C.e_zero]
  have hs (i : Fin 4) : ∑ k, sign i * sign k * Q (C.e i p) (C.e k p) *
      g p (A (C.e i p)) (C.e k p) = sign i * Q (C.e i p) (A (C.e i p)) := by
    conv_rhs => rw [C.decompose p (A (C.e i p)),map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul]
    ring
  have hsum : contraction C f p = 2 * ∑ i, sign i * Q (C.e i p) (A (C.e i p)) := by
    have h₁ : contraction C f p = ∑ i, ∑ k, sign i * sign k * Q (C.e i p) (C.e k p) *
        g p (A (C.e i p)) (C.e k p) + ∑ i, ∑ k, sign i * sign k * Q (C.e i p) (C.e k p) *
          g p (A (C.e k p)) (C.e i p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hd,mul_add]
    have h₂ : ∑ i, ∑ k, sign i * sign k * Q (C.e i p) (C.e k p) *
        g p (A (C.e k p)) (C.e i p) = ∑ i, ∑ k, sign i * sign k * Q (C.e i p) (C.e k p) *
          g p (A (C.e i p)) (C.e k p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show Q (C.e k p) (C.e i p) = Q (C.e i p) (C.e k p) from
        Atoms.stress_symm C f p _ _,mul_comm (sign k)]
    rw [h₁,h₂,Finset.sum_congr rfl fun i _ => hs i,two_mul]
  have hG : ∑ i, sign i * (mvfderiv I f p (C.e i p) * mvfderiv I f p (A (C.e i p))) =
      g p (A G) G := by
    have h : A G = ∑ i, (sign i * mvfderiv I f p (C.e i p)) • A (C.e i p) := by
      conv_lhs => rw [C.decompose p G,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,C.metric.toSmoothMetric.gradient_pairing]
    rw [C.metric.symm p (A G) G,C.metric.toSmoothMetric.gradient_pairing,h,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_assoc]
  have ht : ∑ i, sign i * g p (C.e i p) (A (C.e i p)) =
      Current.divergence C.metric.toSmoothMetric (C.e 0) p := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (trace_frame C p A).symm
    rw [C.metric.symm p (C.e i p)]
  have he (i : Fin 4) : sign i * Q (C.e i p) (A (C.e i p)) =
      sign i * (mvfderiv I f p (C.e i p) * mvfderiv I f p (A (C.e i p))) -
        (1/2) * g p G G * (sign i * g p (C.e i p) (A (C.e i p))) := by
    rw [show Q (C.e i p) (A (C.e i p)) = _ from Atoms.stress_apply f p _ _]
    ring
  rw [hsum,Finset.sum_congr rfl fun i _ => he i,Finset.sum_sub_distrib,← Finset.mul_sum,hG,ht]
  ring

variable {f}

theorem field_diff {Y : ∀ q : M, TangentSpace I q} (hY : SmoothField I Y) :
    MDifferentiableAt I I.tangent (T% Y) p :=
  (Optical.ShortNull.contMDiff_field hY p).mdifferentiableAt (by simp)

/-- `Div J = -(□f Tf + ½Q^{μν}π_{μν})`. -/
theorem divergence_current (hf : SmoothScalar I f) :
    Current.divergence C.metric.toSmoothMetric (current C f) p = -bulk C f p := by
  let hg := C.metric.toSmoothMetric
  have hG : SmoothField I (gradient I g f) := Coarea.smooth_gradient hg hf
  have hT : SmoothField I (C.e 0) := C.smooth 0
  have ha : SmoothScalar I (C.T f) := hf.directional hT
  have hq : SmoothScalar I (fun q => g q (gradient I g f q) (gradient I g f q)) :=
    hg.smooth_pair hG hG
  have hb : SmoothScalar I (fun q => (1/2) * g q (gradient I g f q) (gradient I g f q)) :=
    (SmoothScalar.constant _).mul hq
  have hs {a : M → ℝ} {X : ∀ q : M, TangentSpace I q} (h : MDifferentiableAt I 𝓘(ℝ,ℝ) a p)
      (hX : MDifferentiableAt I I.tangent (T% X) p) :
      MDifferentiableAt I I.tangent (T% fun q => a q • X q) p := h.smul_section hX
  have ha' := ha.neg.mdifferentiable p
  have hb' := hb.mdifferentiable p
  have h₁ : Current.divergence hg (current C f) p =
      -C.T f p * Current.divergence hg (gradient I g f) p +
        mvfderiv I (fun q => -C.T f q) p (gradient I g f p) +
      ((1/2) * g p (gradient I g f p) (gradient I g f p) * Current.divergence hg (C.e 0) p +
        mvfderiv I (fun q => (1/2) * g q (gradient I g f q) (gradient I g f q)) p (C.e 0 p)) := by
    refine (divergence_add hg (hs ha' (field_diff p hG)) (hs hb' (field_diff p hT))).trans ?_
    rw [divergence_smul hg ha' (field_diff p hG),divergence_smul hg hb' (field_diff p hT)]
  have h₂ : mvfderiv I (fun q => -C.T f q) p (gradient I g f p) =
      -(g p (hg.vectorDerivative (gradient I g f) p (gradient I g f p)) (C.e 0 p) +
        g p (gradient I g f p) (hg.vectorDerivative (C.e 0) p (gradient I g f p))) := by
    have h : mvfderiv I (-C.T f) p = -mvfderiv I (C.T f) p := mvfderiv_neg
    have he : C.T f = fun q => g q (gradient I g f q) (C.e 0 q) :=
      funext fun q => (hg.gradient_pairing f q (C.e 0 q)).symm
    refine (DFunLike.congr_fun h _).trans ?_
    change -(mvfderiv I (C.T f) p (gradient I g f p)) = _
    rw [he,hg.pair_deriv hG hT]
  have h₃ : mvfderiv I (fun q => (1/2) * g q (gradient I g f q) (gradient I g f q)) p (C.e 0 p) =
      g p (hg.vectorDerivative (gradient I g f) p (C.e 0 p)) (gradient I g f p) := by
    refine (DFunLike.congr_fun (Coarea.mvfderiv_scale (1/2) (hq.mdifferentiable p)) _).trans ?_
    change (1/2 : ℝ) * mvfderiv I (fun q => g q (gradient I g f q) (gradient I g f q)) p _ = _
    rw [hg.pair_deriv hG hG,C.metric.symm p (gradient I g f p)]
    ring
  have h₄ : Current.divergence hg (gradient I g f) p = C.box f p :=
    trace_frame C p (hg.vectorDerivative (gradient I g f) p)
  have h₅ := Coarea.symmetric_gradient hg hf p (gradient I g f p) (C.e 0 p)
  have h₆ := C.metric.symm p (gradient I g f p)
    (hg.vectorDerivative (C.e 0) p (gradient I g f p))
  refine h₁.trans ?_
  rw [h₂,h₃,h₄,h₅,h₆,bulk,contraction_eq]
  ring

end Curvature.Strategy.Provisional.WaveFlux
