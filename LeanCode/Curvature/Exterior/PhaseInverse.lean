import Curvature.Exterior.InverseJets
import Curvature.Exterior.PhaseInverse.Bounds
import Curvature.Optical.JetDifference

/-!
# Jets of the inverse metric and its defect

Lemma 70.25 (`st:fd094-2:phase-inverse`). Work with the full
Frobenius matrix array and impose symmetry on the open spatial domain.
Positive derivatives of the metric are bounded independently of ε.
In the product for the inverse defect, retain the factor of ε from
the metric defect, including at order zero.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.PhaseInverse

open Angular (Space)
open Einstein (Mat)
open Optical.JetProducts (jet nonneg)
open Weighted.TensorChange (Comparable)

variable {m : ℕ} {Λ L ε : ℝ} {U : Set Space} {h : Space → Mat 3} {x : Space}

def C (m : ℕ) (Λ L : ℝ) : ℝ := 2^m * InverseJets.C 3 Λ (L^2) m * L

theorem C_pos (m : ℕ) (Λ : ℝ) (hl : 0 < L) : 0 < C m Λ L :=
  mul_pos (mul_pos (by positivity) (zero_lt_one.trans_le (InverseJets.one_le ..))) hl

theorem inverse_jet (ho : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hx : x ∈ U)
    (hs : (h x).IsSymm) (hc : Comparable (h x) Λ⁻¹ Λ) (hΛ : 1 ≤ Λ)
    (hl : 0 < L) (hε : ε ≤ L) (hj : jet m (fun y => h y - 1) x ≤ L * ε) :
    jet m (fun y => (h y)⁻¹) x ≤ InverseJets.C 3 Λ (L^2) m := by
  refine InverseJets.jet_le ho hh hx (positive hs hc hΛ).det_pos.ne'
    (operator_le hs hc hΛ) (sq_nonneg L) ?_
  intro n hn hnm
  have he := Optical.JetProducts.term (u := h - fun _ => 1) (x := x) hnm
  rw [iteratedFDeriv_sub_apply ((hh.contDiffAt (ho.mem_nhds hx)).of_le
    (Graph.JetBound.finite n)) contDiffAt_const, iteratedFDeriv_const_of_ne hn.ne',
    Pi.zero_apply, sub_zero] at he
  exact he.trans (hj.trans ((mul_le_mul_of_nonneg_left hε hl.le).trans_eq (sq L).symm))

theorem defect (ho : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hx : x ∈ U)
    (hs : (h x).IsSymm) (hc : Comparable (h x) Λ⁻¹ Λ) (hΛ : 1 ≤ Λ)
    (hl : 0 < L) (hε : ε ≤ L) (hj : jet m (fun y => h y - 1) x ≤ L * ε) :
    jet m (fun y => (h y)⁻¹ - 1) x ≤ C m Λ L * ε := by
  let Q := -ContinuousLinearMap.mul ℝ (Mat 3)
  have hn : ‖Q‖ ≤ 1 := by
    rw [show Q = _ from rfl, norm_neg]
    exact ContinuousLinearMap.opNorm_mul_le _ _
  obtain ⟨ho',ha⟩ := InverseJets.smooth ho hh
  have hx' := ho'.mem_nhds (x := x) ⟨hx,(positive hs hc hΛ).det_pos.ne'⟩
  have he : (fun y => (h y)⁻¹ - 1) =ᶠ[𝓝 x] fun y => Q ((h y)⁻¹) (h y - 1) := by
    filter_upwards [hx'] with y hy
    change (h y)⁻¹ - 1 = -((h y)⁻¹ * (h y - 1))
    rw [Matrix.mul_sub, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy.2), neg_sub]
  rw [Optical.JetProducts.congr he]
  have hi := inverse_jet ho hh hx hs hc hΛ hl hε hj
  have hf : 2^m * ‖Q‖ ≤ 2^m := mul_le_of_le_one_right (by positivity) hn
  have hp := zero_le_one.trans (InverseJets.one_le 3 Λ (L^2) m)
  refine (Optical.JetProducts.bilinear Q (ha.contDiffAt hx')
    ((hh.contDiffAt (ho.mem_nhds hx)).sub contDiffAt_const) m).trans ?_
  exact (mul_le_mul (mul_le_mul hf hi nonneg (by positivity)) hj nonneg (by positivity)).trans_eq
    (by rw [C, mul_assoc (2^m * InverseJets.C 3 Λ (L^2) m)])

/-- Lemma 70.25. The order and the two comparison constants determine
one positive bound before the defect size and the metric are given. -/
theorem estimate (m : ℕ) (hΛ : 1 ≤ Λ) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {U : Set Space} {h : Space → Mat 3},
      ε ∈ Icc (0 : ℝ) L → IsOpen U → ContDiffOn ℝ ∞ h U →
      (∀ x ∈ U, (h x).IsSymm) → (∀ x ∈ U, Comparable (h x) Λ⁻¹ Λ) →
      (∀ x ∈ U, jet m (fun y => h y - 1) x ≤ L * ε) →
      ContDiffOn ℝ ∞ (fun y => (h y)⁻¹) U ∧
      ∀ x ∈ U, ((h x)⁻¹).IsSymm ∧ Comparable (h x)⁻¹ Λ⁻¹ Λ ∧
        (∀ P : Space, ‖euclideanOperator (h x)⁻¹ P‖^2 ≤
          Λ * ⟪P, euclideanOperator (h x)⁻¹ P⟫) ∧
        jet m (fun y => (h y)⁻¹ - 1) x ≤ C * ε := by
  refine ⟨C m Λ L, C_pos m Λ hl, ?_⟩
  intro ε U h hε ho hh hs hc hj
  refine ⟨MatrixBounds.smooth_inverse hh (fun y hy =>
    (positive (hs y hy) (hc y hy) hΛ).det_pos.ne'), fun x hx => ?_⟩
  exact ⟨(hs x hx).inv, comparable (hs x hx) (hc x hx) hΛ, vector (hs x hx) (hc x hx) hΛ,
    defect ho hh hx (hs x hx) (hc x hx) hΛ hl hε.2 (hj x hx)⟩

end Curvature.Exterior.PhaseInverse
