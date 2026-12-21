import Curvature.Heat.Plane.Adjoint
import Curvature.Heat.Plane.Flux

/-!
# A pointwise divergence for connection energy

Lemma 22.11(1) (`st:heat-a:form-domain`). Differentiate each real
coefficient times the fibre pairing. The resulting coefficient derivatives
are exactly the Levi-Civita contribution to the formal adjoint.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {s : B.Section} {z : B.Form}

def FormSmooth (z : B.Form) : Prop := ∀ j, B.SmoothOn (fun x => z x j) univ

def current (s : B.Section) (z : B.Form) (i j : Fin 2) (x : X) : ℂ :=
  (P.flux i j x : ℂ) * inner ℂ (z x j) (s x)

theorem current_smooth (hs : B.SmoothOn s univ) (hz : B.FormSmooth z) (i j : Fin 2) :
    ContDiff ℝ ∞ (B.current P s z i j) :=
  (Complex.ofRealCLM.contDiff.comp (P.flux_smooth i j)).mul
    (contDiffOn_univ.mp (B.smooth_pair hs (hz j)))

theorem current_partial (hs : B.SmoothOn s univ) (hz : B.FormSmooth z) (i j : Fin 2) (x : X) :
    fderiv ℝ (B.current P s z i j) x (axis i) =
      (P.flux i j x : ℂ) * (inner ℂ (z x j) (B.cov s x i) +
        inner ℂ (B.cov (fun y => z y j) x i) (s x)) +
      (fderiv ℝ (P.flux i j) x (axis i) : ℂ) * inner ℂ (z x j) (s x) := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp x
    ((P.flux_smooth i j).differentiable (by simp) x).hasFDerivAt
  have h := (contDiffOn_univ.mp (B.smooth_pair hs (hz j))).differentiable (by simp) x
  refine (DFunLike.congr_fun (ha.mul h.hasFDerivAt).fderiv (axis i)).trans ?_
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,B.metric_rule isOpen_univ (mem_univ x) hs (hz j),
    cov]
  ring

private theorem current_metric (x : X) (u : Fin 2 → ℂ) :
    (∑ i, ∑ j, (fderiv ℝ (P.flux i j) x (axis i) : ℂ) * u j) =
      -∑ j, ∑ i, ∑ k, (P.flux i k x : ℂ) * (P.Γ j i k x : ℂ) * u j := by
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,← Complex.ofReal_sum,P.divergence_flux]
  simp only [Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul,neg_mul,Finset.sum_mul]

theorem current_divergence (hs : B.SmoothOn s univ) (hz : B.FormSmooth z) (x : X) :
    (∑ i, ∑ j, fderiv ℝ (B.current P s z i j) x (axis i)) =
      (P.ρ x : ℂ) * P.formPair x (B.cov s x) (z x) -
        (P.ρ x : ℂ) * inner ℂ (B.formalAdjoint P z x) (s x) := by
  simp only [B.current_partial P hs hz,Finset.sum_add_distrib]
  rw [current_metric P x (fun j => inner ℂ (z x j) (s x))]
  simp only [Comparable.formPair,formalAdjoint,induced,inner_neg_left,inner_add_left,inner_sub_left,
    inner_smul_left,Complex.conj_ofReal,Comparable.flux,Complex.ofReal_mul,Fin.sum_univ_two]
  ring

end Curvature.Heat.Plane.BundleData
