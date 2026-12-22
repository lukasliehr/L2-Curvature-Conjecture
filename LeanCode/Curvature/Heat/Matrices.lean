import Curvature.Heat.Matrices.Factor

/-!
# The two fixed-leaf comparison matrices

Lemma 22.25 (`st:heat-b:matrices`). Both coefficient fields use the
same real multipliers. The forward inequality is a consequence of
strong summation of the spectral bands, with no summability assumption
on the norms. The reverse one follows from an exact finite product.
-/

open Filter Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Heat.Profiles

variable (p : Profiles) (C : Bands.Cutoff)

section Operators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Algebra ℝ (E →L[𝕜] E)] (op : Symbol →ₐ[ℝ] (E →L[𝕜] E))
    (hn : ∀ g, ‖op g‖ ≤ ‖g‖) (hd : DenseRange (op coord))

structure Comparison : Prop where
  product : ∀ (j k : ℕ) (x : E),
    ‖p.H op j (C.project op k x)‖ ≤ p.M j k * ‖C.project op k x‖
  heat : ∀ (j : ℕ) (x : E),
    ‖p.H op j x‖ₑ ≤ ∑' k, ENNReal.ofReal (p.M j k) * ‖C.project op k x‖ₑ
  factor : ∀ k, C.project op k = op (p.Φ C k) * ∑ j ∈ p.I k, p.H op j
  band : ∀ (k : ℕ) (x : E),
    ‖C.project op k x‖ₑ ≤ ∑' j, ENNReal.ofReal (p.M' k j) * ‖p.H op j x‖ₑ

include hn in
theorem product_bound (j k : ℕ) (x : E) :
    ‖p.H op j (C.project op k x)‖ ≤ p.M j k * ‖C.project op k x‖ := by
  have he : op (p.h j * C.wide k) * C.project op k = p.H op j * C.project op k := by
    rw [map_mul,mul_assoc]
    exact congrArg (fun T => op (p.h j) * T) (C.enlarge_project op k)
  change ‖(p.H op j * C.project op k) x‖ ≤ _
  rw [← he]
  exact (op _).le_of_opNorm_le ((hn _).trans (p.norm_h_wide C j k)) _

include hn hd in
theorem heat_bound (j : ℕ) (x : E) :
    ‖p.H op j x‖ₑ ≤ ∑' k, ENNReal.ofReal (p.M j k) * ‖C.project op k x‖ₑ := by
  have hs := (p.H op j).hasSum (C.band_hasSum op hn hd x)
  refine hs.enorm_le_of_bounded ENNReal.summable.hasSum fun k => ?_
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (p.M_pos j k).le]
  exact ENNReal.ofReal_le_ofReal (p.product_bound C op hn j k x)

theorem factorization (k : ℕ) :
    C.project op k = op (p.Φ C k) * ∑ j ∈ p.I k, p.H op j := by
  rw [Bands.Cutoff.project,← p.Φ_mul C k,map_mul,blockSum,map_sum]
  rfl

include hn in
theorem finite_band_bound (k : ℕ) (x : E) :
    ‖C.project op k x‖ ≤ 2 * ∑ j ∈ p.I k, ‖p.H op j x‖ := by
  rw [p.factorization C op k]
  change ‖op (p.Φ C k) ((∑ j ∈ p.I k, p.H op j) x)‖ ≤ _
  rw [sum_apply]
  exact ((op _).le_of_opNorm_le ((hn _).trans (p.Φ_norm C k)) _).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))

include hn in
theorem band_bound (k : ℕ) (x : E) :
    ‖C.project op k x‖ₑ ≤ ∑' j, ENNReal.ofReal (p.M' k j) * ‖p.H op j x‖ₑ := by
  refine le_trans ?_ (ENNReal.sum_le_tsum (p.I k))
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (p.finite_band_bound C op hn k x)).trans_eq ?_
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [M',if_pos hj,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ofReal_norm]

include hn hd in
theorem matrices : p.Comparison C op :=
  ⟨p.product_bound C op hn,p.heat_bound C op hn hd,
    p.factorization C op,p.band_bound C op hn⟩

end Operators

attribute [local instance] InnerProductSpace.complexToReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem complex_matrices (F : ClosedForm E V) : p.Comparison C F.op :=
  p.matrices C F.op F.norm_op_le (by rw [F.op_coord]; exact F.resolvent_dense)

theorem real_matrices {F : ClosedForm E V} (A : F.Conjugation) : p.Comparison C A.op :=
  p.matrices C A.op A.norm_op_le (by rw [A.op_coord]; exact A.resolvent_dense)

/-- The same matrices act on the complex space and on its fixed real part. -/
def Comparisons {F : ClosedForm E V} (A : F.Conjugation) : Prop :=
  p.Comparison C F.op ∧ p.Comparison C A.op

theorem comparisons {F : ClosedForm E V} (A : F.Conjugation) : p.Comparisons C A :=
  ⟨p.complex_matrices C F,p.real_matrices C A⟩

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

open Plane

theorem matrices_on_bundles (B : BundleData) {c : ℝ} (g : Comparable c) :
    p.Comparisons C (B.realForm g) ∧ p.Comparisons C (B.realForm₁ g) :=
  ⟨p.comparisons C _,p.comparisons C _⟩

end Curvature.Heat.Profiles
