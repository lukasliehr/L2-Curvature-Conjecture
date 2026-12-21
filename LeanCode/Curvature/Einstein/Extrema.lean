import Curvature.Einstein.Basic

/-!
# The spectral constants of a coefficient region

Definition 27.6 and Lemma 27.7. The eigenvalues are ordered with
multiplicity. Their least value is realized on a unit vector and is
continuous in the inverse spatial block by the perturbation inequality.

See `st:einstein-a:setting`, `st:einstein-a:regions`.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

open Symmetric

abbrev SpatialVector := EuclideanSpace ℝ (Fin 3)

def spectrum (z : Sym 4) :=
  orderedSpectrum ((symm z).inv.submatrix Fin.succ)

def least (z : Sym 4) : ℝ := (spectrum z).value 0

theorem le_least_iff (z : Sym 4) (c : ℝ) :
    c ≤ least z ↔ ∀ v : SpatialVector, c * ‖v‖^2 ≤
      v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp := by
  let a := spectrum z
  constructor
  · intro hc v
    refine (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖)).trans ?_
    have h := a.lower 0 (x := v) (fun _ hl => (Fin.not_lt_zero _ hl).elim)
    rw [inner_eq_dot,Matrix.toLpLin_apply] at h
    exact h
  · intro hc
    have H := hc (a.basis 0)
    change c * ‖a.basis 0‖ ^ 2 ≤
      (a.basis 0).ofLp ⬝ᵥ ((z.val⁻¹).submatrix Fin.succ Fin.succ) *ᵥ (a.basis 0).ofLp at H
    rw [a.eigen 0,dotProduct_smul,← inner_eq_dot,real_inner_self_eq_norm_sq,
      a.basis.norm_eq_one,one_pow,mul_one,smul_eq_mul,mul_one] at H
    exact H

theorem inverse_smooth :
    ContDiffOn ℝ ∞ (fun z : Sym 4 => z.val⁻¹) regular := by
  have hc : ContDiff ℝ ∞ (fun z : Sym 4 => z.val) :=
    (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.contDiff
  apply (matrix_inverse_smooth (Fin 4)).2.1.comp hc.contDiffOn
  intro z hz
  exact isUnit_iff_ne_zero.mp (z.val.isUnit_iff_isUnit_det.mp hz)

theorem spatial_inverse_continuous :
    ContinuousOn (fun z : Sym 4 => spatial z.val⁻¹) regular :=
  (continuous_id.matrix_submatrix Fin.succ Fin.succ).comp_continuousOn inverse_smooth.continuousOn

theorem continuousOn_least : ContinuousOn least regular := by
  intro z hz
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hd,hs⟩ := Metric.continuousWithinAt_iff.mp
    (spatial_inverse_continuous z hz) ε hε
  refine ⟨δ,hd,fun y hy h => ?_⟩
  have h' := hs hy h
  rw [dist_eq_norm] at h'
  rw [Real.dist_eq]
  exact ((spectrum y).perturbation (spectrum z) 0).trans_lt h'

theorem least_pos {z : Sym 4} (hz : (spatial z.val⁻¹).PosDef) : 0 < least z := by
  let a := spectrum z
  have H := hz.dotProduct_mulVec_pos (show (a.basis 0).ofLp ≠ 0 from
    fun h => a.basis.toBasis.ne_zero 0 (WithLp.ofLp_injective 2 h))
  rw [star_trivial,spatial,a.eigen 0,dotProduct_smul,← inner_eq_dot,
    real_inner_self_eq_norm_sq,a.basis.norm_eq_one,one_pow,smul_eq_mul,mul_one] at H
  exact H

namespace Region

variable (K : Region) {z : Sym 4}

def lam : ℝ := sInf ((fun z => min (-(z.val⁻¹ 0 0)) (least z)) '' K.carrier)

def bound : ℝ := sSup ((fun z : Sym 4 => ‖z.val‖ + ‖z.val⁻¹‖) '' K.carrier)

theorem regular_subset : K.carrier ⊆ regular := fun _ hz => K.unit hz

theorem lower_continuous :
    ContinuousOn (fun z : Sym 4 => min (-(z.val⁻¹ 0 0)) (least z)) K.carrier :=
  (((continuous_id.matrix_elem 0 0).comp_continuousOn inverse_smooth.continuousOn).neg.inf
    continuousOn_least).mono K.regular_subset

theorem upper_continuous :
    ContinuousOn (fun z : Sym 4 => ‖z.val‖ + ‖z.val⁻¹‖) K.carrier :=
  (continuous_subtype_val.norm.continuousOn.add inverse_smooth.continuousOn.norm).mono K.regular_subset

theorem lam_attained :
    ∃ z ∈ K.carrier, min (-(z.val⁻¹ 0 0)) (least z) = K.lam :=
  (K.compact.image_of_continuousOn K.lower_continuous).sInf_mem (K.nonempty.image _)

theorem bound_attained :
    ∃ z ∈ K.carrier, ‖z.val‖ + ‖z.val⁻¹‖ = K.bound :=
  (K.compact.image_of_continuousOn K.upper_continuous).sSup_mem (K.nonempty.image _)

theorem lam_pos : 0 < K.lam := by
  obtain ⟨x,hx,he⟩ := K.lam_attained
  rw [← he]
  exact lt_min (neg_pos.mpr (K.time hx)) (least_pos (K.positive hx))

theorem lam_le (hz : z ∈ K.carrier) : K.lam ≤ min (-(z.val⁻¹ 0 0)) (least z) :=
  csInf_le (K.compact.image_of_continuousOn K.lower_continuous).bddBelow (mem_image_of_mem _ hz)

theorem lam_time (hz : z ∈ K.carrier) : K.lam ≤ -(z.val⁻¹ 0 0) :=
  (K.lam_le hz).trans (min_le_left _ _)

theorem lam_spatial (hz : z ∈ K.carrier) (v : SpatialVector) :
    K.lam * ‖v‖^2 ≤ v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp :=
  (le_least_iff z K.lam).mp ((K.lam_le hz).trans (min_le_right _ _)) v

theorem le_bound (hz : z ∈ K.carrier) : ‖z.val‖ + ‖z.val⁻¹‖ ≤ K.bound :=
  le_csSup (K.compact.image_of_continuousOn K.upper_continuous).bddAbove (mem_image_of_mem _ hz)

theorem inverse_norm (hz : z ∈ K.carrier) : ‖z.val⁻¹‖ ≤ K.bound :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (K.le_bound hz)

end Region
end Curvature.Einstein
