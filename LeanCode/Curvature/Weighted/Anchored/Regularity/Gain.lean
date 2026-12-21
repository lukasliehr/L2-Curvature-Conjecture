import Curvature.Weighted.Anchored.Regularity.Derivative

/-!
# Interior regularity for a curl-free column

For `st:fd204-1:anchored-correction`, apply the local Hessian theorem
to each component after differentiating the flux equation in its
coordinate direction. Higher orders follow by applying the same
argument to the differentiated first-order system. Local estimates
already include localization and gluing of weak derivatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Anchored.Regularity

open Sobolev Mixed
open Elliptic (Mat)
open Elliptic.DifferenceQuotient (coord matrixAction applyField WeakDivergence local_hessian)
variable {m : ℕ} {U F : X → X} {q : X → Mat}

def source (F : X → X) (x : X) := -(∑ i : Fin 3, d i F x i)

theorem local_source (hf : LocalSobolev ⊤ 1 F) : LocalL2 ⊤ (source F) := by
  intro K hk hK
  exact (memLp_finsetSum (f := fun i x => d i F x i) Finset.univ
    (fun i _ => ((hf.first_derivative i).localL2 K hk hK).eval_piLp i)).neg

private theorem component_test {H : X → X} (hh : LocalL2 ⊤ H)
    (φ : Test) (i : Fin 3) : Integrable (fun x => fderiv ℝ φ x (axis i) * H x i) := by
  have he : LocalL2 ⊤ (fun x => H x i) := fun K hk hK => (hh K hk hK).eval_piLp i
  exact integrable_test_smul he.locallyIntegrable (testD [axis i] φ)

theorem weak_divergence (hq : ContDiff ℝ ∞ q) (hu : LocalL2 ⊤ U)
    (hf : LocalSobolev ⊤ 1 F) (hd : NoDiv (flux q U F)) :
    WeakDivergence ⊤ (applyField q U) (source F) := by
  intro φ
  have hqU : LocalL2 ⊤ (applyField q U) :=
    (local_apply hq (localSobolev_zero.mpr hu)).localL2
  have hh (i : Fin 3) : (∫ x, fderiv ℝ φ x (axis i) * flux q U F x i) =
      (∫ x, fderiv ℝ φ x (axis i) * applyField q U x i) -
      (∫ x, φ x * d i F x i) := by
    have he := (derivative_entry hf i i).equation φ
    simp only [List.length_singleton,pow_one,smul_eq_mul,neg_one_mul,testD_cons,testD_nil] at he
    simp only [flux,PiLp.add_apply,mul_add,he,sub_neg_eq_add,applyField]
    exact integral_add (component_test hqU φ i) (component_test hf.localL2 φ i)
  have he := hd φ
  simp only [hh,Finset.sum_sub_distrib,sub_eq_zero] at he
  rw [Opens.coe_top,Measure.restrict_univ]
  have hcomm (x : X) : ⟪applyField q U x,Elliptic.DifferenceQuotient.gradient φ x⟫ =
      ⟪Elliptic.DifferenceQuotient.gradient φ x,applyField q U x⟫ := real_inner_comm _ _
  simp_rw [hcomm]
  simp only [PiLp.inner_apply,Real.inner_apply,source,neg_mul,integral_neg,neg_neg]
  change (∫ x, ∑ i : Fin 3, fderiv ℝ φ x (axis i) * applyField q U x i) = _
  rw [integral_finsetSum _ (fun i _ => component_test hqU φ i),he]
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (fun x => φ x * d i F x i) :=
    integrable_test_smul (derivative_entry hf i i).target φ
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  exact .of_forall fun x => by dsimp only; rw [← Finset.mul_sum,mul_comm]

theorem gain_one (hq : ContDiff ℝ ∞ q) (hp : ∀ x, (q x).PosDef)
    (hu : LocalSobolev ⊤ 1 U) (hf : LocalSobolev ⊤ 2 F)
    (hc : CurlFree U) (hd : NoDiv (flux q U F)) : LocalSobolev ⊤ 2 U := by
  apply local_entries.mpr
  intro j
  have hh := local_correction hq hu hf j
  have hw := weak_gradient hu hc j
  have hj := (local_entries.mp hu j).localL2
  have hg := (hu.first_derivative j).localL2
  have he := weak_divergence hq hg hh (differentiated hq hu (hf.of_le (by decide)) hd j)
  obtain ⟨H,hH⟩ := local_hessian hq.contDiffOn (fun x _ => hp x) hj hw hg (local_source hh) he
  have hH' : LocalL2 ⊤ H := hH.1
  exact local_of_hessian hj hg hH' hw
    ((Elliptic.weak_hessian_eq hw hg.locallyIntegrable hH'.locallyIntegrable).mp hH.2)

theorem gain (hq : ContDiff ℝ ∞ q) (hp : ∀ x, (q x).PosDef)
    (hu : LocalSobolev ⊤ (m+1) U) (hf : LocalSobolev ⊤ (m+2) F)
    (hc : CurlFree U) (hd : NoDiv (flux q U F)) : LocalSobolev ⊤ (m+2) U := by
  induction m generalizing U F with
  | zero => exact gain_one hq hp hu hf hc hd
  | succ m ih =>
    have hu' := hu.of_le (by omega : 1 ≤ m + 1 + 1)
    have hf' := hf.of_le (by omega : 1 ≤ m + 1 + 2)
    apply promote hu'
    intro j
    exact ih (hu.first_derivative j) (local_correction hq hu hf j)
      (derivative_curl (hu.of_le (by omega)) hc j) (differentiated hq hu' hf' hd j)

end Curvature.Weighted.Anchored.Regularity
