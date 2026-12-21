import Curvature.Einstein.CanonicalRegions.Basic
import Curvature.Einstein.Extrema

/-!
# Canonical pairs and the Minkowski singleton

For `st:einstein-a:regions`(3), increasing a positive parameter strictly
places the old bounds inside the new ones. The minimum eigenvalue tests
all spatial vectors simultaneously.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

variable {Λ Λ' : ℝ} {z : Sym 4}

theorem canonicalSet_iff_least :
    z ∈ canonicalSet Λ ↔ IsUnit z.val ∧ ‖z.val‖ ≤ Λ ∧ ‖z.val⁻¹‖ ≤ Λ ∧ z.val⁻¹ 0 0 ≤ -Λ⁻¹ ∧
      Λ⁻¹ ≤ least z := by
  rw [mem_canonicalSet,le_least_iff]

def strictCanonical (Λ : ℝ) : Set (Sym 4) :=
  {z | IsUnit z.val ∧ ‖z.val‖ < Λ ∧ ‖z.val⁻¹‖ < Λ ∧ z.val⁻¹ 0 0 < -Λ⁻¹ ∧ Λ⁻¹ < least z}

theorem lt_least_iff (z : Sym 4) (c : ℝ) :
    c < least z ↔ ∀ v : SpatialVector, v ≠ 0 →
      c * ‖v‖^2 < v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp := by
  constructor
  · intro hc v hv
    exact (mul_lt_mul_of_pos_right hc (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      ((le_least_iff z (least z)).mp le_rfl v)
  · intro h
    let a := spectrum z
    have H := h (a.basis 0) (a.basis.toBasis.ne_zero 0)
    change c * ‖a.basis 0‖^2 <
      (a.basis 0).ofLp ⬝ᵥ ((z.val⁻¹).submatrix Fin.succ Fin.succ) *ᵥ (a.basis 0).ofLp at H
    rw [a.eigen 0,dotProduct_smul,← Symmetric.inner_eq_dot,real_inner_self_eq_norm_sq,
      a.basis.norm_eq_one,one_pow,mul_one,smul_eq_mul,mul_one] at H
    exact H

theorem mem_strictCanonical :
    z ∈ strictCanonical Λ ↔ IsUnit z.val ∧ ‖z.val‖ < Λ ∧ ‖z.val⁻¹‖ < Λ ∧ z.val⁻¹ 0 0 < -Λ⁻¹ ∧
      ∀ v : SpatialVector, v ≠ 0 → Λ⁻¹ * ‖v‖^2 < v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp := by
  rw [← lt_least_iff]
  rfl

theorem strictCanonical_open (Λ : ℝ) : IsOpen (strictCanonical Λ) := by
  have he : regular = (fun z : Sym 4 => z.val) ⁻¹' {A : Mat 4 | A.det ≠ 0} := by
    ext z
    exact z.val.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero
  have ho : IsOpen regular := by
    rw [he]
    exact (matrix_inverse_smooth _).1.preimage continuous_subtype_val
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hu,hn,hi,ht,hl⟩
  have hz : regular ∈ 𝓝 z := ho.mem_nhds hu
  have hc := inverse_smooth.continuousOn.continuousAt hz
  have h₀ : ContinuousAt (fun w : Sym 4 => w.val⁻¹ 0 0) z :=
    (show Continuous (fun w : Mat 4 => w 0 0) by fun_prop).continuousAt.comp hc
  have hn' : ContinuousAt (fun w : Sym 4 => ‖w.val‖) z :=
    continuous_subtype_val.norm.continuousAt
  filter_upwards [hz,hn'.eventually (gt_mem_nhds hn),hc.norm.eventually (gt_mem_nhds hi),
    h₀.eventually (gt_mem_nhds ht),(continuousOn_least.continuousAt hz).eventually
      (lt_mem_nhds hl)] with w hw hnw hiw htw hlw
  exact ⟨hw,hnw,hiw,htw,hlw⟩

theorem strictCanonical_subset (Λ : ℝ) : strictCanonical Λ ⊆ canonicalSet Λ := by
  rintro z ⟨hu,hn,hi,ht,hl⟩
  exact canonicalSet_iff_least.mpr ⟨hu,hn.le,hi.le,ht.le,hl.le⟩

theorem canonicalSet_strict (hΛ : 0 < Λ) (hlt : Λ < Λ') :
    canonicalSet Λ ⊆ strictCanonical Λ' := by
  have he := (inv_lt_inv₀ (hΛ.trans hlt) hΛ).mpr hlt
  intro z hz
  obtain ⟨hu,hn,hi,ht,hl⟩ := canonicalSet_iff_least.mp hz
  exact ⟨hu,hn.trans_lt hlt,hi.trans_lt hlt,ht.trans_lt (neg_lt_neg he),he.trans_le hl⟩

theorem canonicalSet_interior (hΛ : 0 < Λ) (hlt : Λ < Λ') :
    canonicalSet Λ ⊆ interior (canonicalSet Λ') :=
  (canonicalSet_strict hΛ hlt).trans
    (interior_maximal (strictCanonical_subset _) (strictCanonical_open _))

theorem canonical_pair (hΛ : 1 ≤ Λ) :
    (canonical hΛ).Pair (canonical (show 1 ≤ 2*Λ from by linarith)) :=
  canonicalSet_interior (zero_lt_one.trans_le hΛ) (by linarith)

theorem canonical_lam_lower (hΛ : 1 ≤ Λ) : Λ⁻¹ ≤ (canonical hΛ).lam := by
  obtain ⟨z,hz,he⟩ := (canonical hΛ).lam_attained
  obtain ⟨_,_,_,ht,hl⟩ := canonicalSet_iff_least.mp hz
  rw [← he]
  exact le_min (le_neg.mpr ht) hl

theorem canonical_bound_le (hΛ : 1 ≤ Λ) : (canonical hΛ).bound ≤ 2*Λ := by
  obtain ⟨z,hz,he⟩ := (canonical hΛ).bound_attained
  rw [← he,two_mul]
  exact add_le_add hz.2.1 hz.2.2.1

theorem eta_least : least eta = 1 := by
  apply le_antisymm
  · have h := (le_least_iff eta (least eta)).mp le_rfl ((spectrum eta).basis 0)
    rw [eta_quadratic,(spectrum eta).basis.norm_eq_one,one_pow,mul_one] at h
    exact h
  · rw [le_least_iff]
    intro v
    rw [eta_quadratic,one_mul]

theorem etaRegion_lam : etaRegion.lam = 1 := by
  rw [Region.lam]
  change sInf ((fun z : Sym 4 => min (-(z.val⁻¹ 0 0)) (least z)) '' {eta}) = _
  rw [image_singleton,csInf_singleton,eta_time,eta_least,neg_neg,min_self]

theorem etaRegion_bound : etaRegion.bound = 2 := by
  rw [Region.bound]
  change sSup ((fun z : Sym 4 => ‖z.val‖ + ‖z.val⁻¹‖) '' {eta}) = _
  rw [image_singleton,csSup_singleton,eta_inv,eta_norm]
  norm_num

end Curvature.Einstein
