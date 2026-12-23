import Curvature.Optical.Lapse.Bounds.Lengths

/-!
# The Hessian of the lapse and its derivative in the connection arrays

For `st:fd109-1:lapse-spatial`. The Hessian of the lapse has the entries `n B_ij` with
`B_ij = e_i a_j - r_i^m_j a_m + a_i a_j`. With the lengths of the arrays this gives
`|∇²n| ≤ |dA_0| + (|A|+|a|)|a|` and a bound for `|∇∇²n|` with one term `|ddA_0|` and products.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open Framed (dentry len)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_product arrayNorm_contract)
open Green.LogLapse (P dK)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint} {t : ℝ}

/-- The entries of the Hessian of the lapse, divided by the lapse. -/
def bb (i j : Fin 3) (z : ChartPoint) : ℝ :=
  B.ds (B.aa j) i z - ∑ m : Fin 3, B.A i.succ z m.succ j.succ * B.aa m z + B.aa i z * B.aa j z

theorem rotation_smooth (i m j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => B.A i.succ z m.succ j.succ) (slab s) := B.A_smooth _ _ _

theorem rotation_product (i m j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => B.A i.succ z m.succ j.succ * B.aa m z) (slab s) :=
  (B.rotation_smooth i m j).mul (B.aa_smooth m)

theorem bb_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (B.bb i j) (slab s) :=
  ((B.ds_smooth (B.aa_smooth j) i).sub (ContDiffOn.sum fun m _ => B.rotation_product i m j)).add
    ((B.aa_smooth i).mul (B.aa_smooth j))

section Entries
variable (hz : z ∈ slab s)
include hz

theorem hess_lapse (i j : Fin 3) : B.entry (B.hess B.n) i j z = B.n z * B.bb i j z := by
  have he : EqOn (B.ds B.n j) (fun y => B.n y * B.aa j y) (slab s) := fun _ hy => B.ds_lapse hy j
  have h : ∑ m : Fin 3, B.A i.succ z m.succ j.succ * (B.n z * B.aa m z) =
      B.n z * ∑ m : Fin 3, B.A i.succ z m.succ j.succ * B.aa m z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [B.hess_entry B.lapse_smooth hz,B.ds_congr hz he,B.ds_mul B.lapse_smooth (B.aa_smooth j) hz]
  simp only [B.ds_lapse hz]
  rw [h,bb]
  ring

theorem ds_bb (l i j : Fin 3) : B.ds (B.bb i j) l z = B.ds (B.ds (B.aa j) i) l z -
    (∑ m : Fin 3, B.ds (fun y => B.A i.succ y m.succ j.succ) l z * B.aa m z +
      ∑ m : Fin 3, B.A i.succ z m.succ j.succ * B.ds (B.aa m) l z) +
        (B.ds (B.aa i) l z * B.aa j z + B.aa i z * B.ds (B.aa j) l z) := by
  have hs : ContDiffOn ℝ ∞ (fun y => ∑ m : Fin 3, B.A i.succ y m.succ j.succ * B.aa m y) (slab s) :=
    ContDiffOn.sum fun m _ => B.rotation_product i m j
  have h₁ := B.ds_add ((B.ds_smooth (B.aa_smooth j) i).sub hs)
    ((B.aa_smooth i).mul (B.aa_smooth j)) hz l
  have h₂ := B.ds_sub (B.ds_smooth (B.aa_smooth j) i) hs hz l
  have h₃ := B.ds_sum (fun m => B.rotation_product i m j) hz l
  have h₄ := B.ds_mul (B.aa_smooth i) (B.aa_smooth j) hz l
  have h₅ (m : Fin 3) := B.ds_mul (B.rotation_smooth i m j) (B.aa_smooth m) hz l
  rw [Finset.sum_congr rfl fun m _ => h₅ m,Finset.sum_add_distrib] at h₃
  rw [← h₃,← h₄,← h₂]
  exact h₁

theorem third_lapse (l i j : Fin 3) : B.dentry (B.entry (B.hess B.n)) l i j z =
    B.n z * (B.aa l z * B.bb i j z + B.ds (B.bb i j) l z -
      ∑ m : Fin 3, B.A l.succ z m.succ i.succ * B.bb m j z -
        ∑ m : Fin 3, B.A l.succ z m.succ j.succ * B.bb i m z) := by
  have he : EqOn (B.entry (B.hess B.n) i j) (fun y => B.n y * B.bb i j y) (slab s) :=
    fun _ hy => B.hess_lapse hy i j
  have h (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) : ∑ m, u m * (B.n z * v m) = B.n z * ∑ m, u m * v m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [dentry,B.ds_congr hz he,B.ds_mul B.lapse_smooth (B.bb_smooth i j) hz,B.ds_lapse hz]
  simp only [B.hess_lapse hz]
  rw [h (fun m => B.A l.succ z m.succ i.succ),h (fun m => B.A l.succ z m.succ j.succ)]
  ring

end Entries

theorem bb_len : arrayNorm (fun p : Fin 3 × Fin 3 => B.bb p.1 p.2 z) ≤
    len (B.d B.temporal) z + (len B.spatial z + len B.aa z) * len B.aa z := by
  let P₁ (p : Fin 3 × Fin 3) := B.ds (B.aa p.2) p.1 z
  let P₂ (p : Fin 3 × Fin 3) := ∑ m : Fin 3, B.A p.1.succ z m.succ p.2.succ * B.aa m z
  let P₃ (p : Fin 3 × Fin 3) := B.aa p.1 z * B.aa p.2 z
  have h₁ : arrayNorm P₁ ≤ len (B.d B.temporal) z := B.daa_len
  have h₂ : arrayNorm P₂ ≤ len B.spatial z * len B.aa z :=
    (arrayNorm_vector (fun p : (Fin 3 × Fin 3) × Fin 3 => B.A p.1.1.succ z p.2.succ p.1.2.succ)
      fun m => B.aa m z).trans (mul_le_mul_of_nonneg_right B.rotation_len (arrayNorm_nonneg _))
  have h₃ : arrayNorm P₃ = len B.aa z * len B.aa z :=
    arrayNorm_product (fun i => B.aa i z) fun j => B.aa j z
  have h₄ := arrayNorm_sum (fun p => P₁ p - P₂ p) P₃
  have h₅ := arrayNorm_two P₁ P₂
  change arrayNorm (fun p => P₁ p - P₂ p + P₃ p) ≤ _
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem dbb_len (hz : z ∈ slab s) :
    arrayNorm (fun p : Fin 3 × Fin 3 × Fin 3 => B.ds (B.bb p.2.1 p.2.2) p.1 z) ≤
      len (B.d (B.d B.temporal)) z + len (B.d B.spatial) z * len B.aa z +
        (len B.spatial z + 2 * len B.aa z) * len (B.d B.temporal) z := by
  let P₁ (p : Fin 3 × Fin 3 × Fin 3) := B.ds (B.ds (B.aa p.2.2) p.2.1) p.1 z
  let P₂ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.ds (fun y => B.A p.2.1.succ y m.succ p.2.2.succ) p.1 z * B.aa m z
  let P₃ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.A p.2.1.succ z m.succ p.2.2.succ * B.ds (B.aa m) p.1 z
  let P₄ (p : Fin 3 × Fin 3 × Fin 3) := B.ds (B.aa p.2.1) p.1 z * B.aa p.2.2 z
  let P₅ (p : Fin 3 × Fin 3 × Fin 3) := B.aa p.2.1 z * B.ds (B.aa p.2.2) p.1 z
  have ha : 0 ≤ len B.aa z := arrayNorm_nonneg _
  have hr : 0 ≤ len B.spatial z := arrayNorm_nonneg _
  have h₁ : arrayNorm P₁ ≤ len (B.d (B.d B.temporal)) z := B.ddaa_len
  have h₂ : arrayNorm P₂ ≤ len (B.d B.spatial) z * len B.aa z :=
    (arrayNorm_vector (fun p : (Fin 3 × Fin 3 × Fin 3) × Fin 3 =>
      B.ds (fun y => B.A p.1.2.1.succ y p.2.succ p.1.2.2.succ) p.1.1 z) fun m => B.aa m z).trans
        (mul_le_mul_of_nonneg_right B.drotation_len ha)
  have hd : arrayNorm (fun p : Fin 3 × Fin 3 => B.ds (B.aa p.1) p.2 z) ≤ len (B.d B.temporal) z :=
    (arrayNorm_injective Prod.swap_injective fun p : Fin 3 × Fin 3 => B.ds (B.aa p.2) p.1 z).trans
      B.daa_len
  have h₃ : arrayNorm P₃ ≤ len B.spatial z * len (B.d B.temporal) z :=
    (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 => (p.2,p.1)) Prod.swap_injective
      _).trans ((arrayNorm_contract (fun p : (Fin 3 × Fin 3) × Fin 3 =>
        B.A p.1.1.succ z p.2.succ p.1.2.succ) fun p : Fin 3 × Fin 3 => B.ds (B.aa p.1) p.2 z).trans
          (mul_le_mul B.rotation_len hd (arrayNorm_nonneg _) hr))
  have h₄ : arrayNorm P₄ ≤ len (B.d B.temporal) z * len B.aa z :=
    (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 => ((p.1,p.2.1),p.2.2))
      (Equiv.prodAssoc _ _ _).symm.injective _).trans ((arrayNorm_product (fun p : Fin 3 × Fin 3 =>
        B.ds (B.aa p.2) p.1 z) fun j => B.aa j z).trans_le
          (mul_le_mul_of_nonneg_right B.daa_len ha))
  have h₅ : arrayNorm P₅ ≤ len B.aa z * len (B.d B.temporal) z :=
    (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 => (p.2.1,(p.1,p.2.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)) _).trans ((arrayNorm_product (fun i => B.aa i z)
          fun p : Fin 3 × Fin 3 => B.ds (B.aa p.2) p.1 z).trans_le
            (mul_le_mul_of_nonneg_left B.daa_len ha))
  have he : (fun p : Fin 3 × Fin 3 × Fin 3 => B.ds (B.bb p.2.1 p.2.2) p.1 z) =
      fun p => P₁ p - (P₂ p + P₃ p) + (P₄ p + P₅ p) := funext fun p => B.ds_bb hz p.1 p.2.1 p.2.2
  rw [he]
  have h₆ := arrayNorm_sum (fun p => P₁ p - (P₂ p + P₃ p)) fun p => P₄ p + P₅ p
  have h₇ := arrayNorm_two P₁ fun p => P₂ p + P₃ p
  have h₈ := arrayNorm_sum P₂ P₃
  have h₉ := arrayNorm_sum P₄ P₅
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

section Leaf
variable (ht : t ∈ Icc 0 s) (x : X)

/-- The pointwise bound of the Hessian of the lapse. -/
theorem hessian_le : P (B.leaf_riemannian ht) (fun y => B.n (t,y)) x ≤
    len (B.d B.temporal) (t,x) + (len B.spatial (t,x) + len B.aa (t,x)) * len B.aa (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  rw [B.hessian_len B.lapse_smooth ht x,
    show (fun p : Fin 3 × Fin 3 => B.entry (B.hess B.n) p.1 p.2 (t,x)) =
      fun p => B.n (t,x) * B.bb p.1 p.2 (t,x) from funext fun p => B.hess_lapse hz p.1 p.2]
  exact (B.lapse_scale hz _).trans B.bb_len

/-- The pointwise bound of the covariant derivative of the Hessian of the lapse. -/
theorem third_le : dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric fun y => B.n (t,y)) x ≤
    len (B.d (B.d B.temporal)) (t,x) + len (B.d B.spatial) (t,x) * len B.aa (t,x) +
      3 * ((len B.spatial (t,x) + len B.aa (t,x)) * len (B.d B.temporal) (t,x)) +
        2 * ((len B.spatial (t,x) + len B.aa (t,x)) *
          ((len B.spatial (t,x) + len B.aa (t,x)) * len B.aa (t,x))) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  set z : ChartPoint := (t,x)
  let b (p : Fin 3 × Fin 3) := B.bb p.1 p.2 z
  let P₁ (p : Fin 3 × Fin 3 × Fin 3) := B.aa p.1 z * B.bb p.2.1 p.2.2 z
  let P₂ (p : Fin 3 × Fin 3 × Fin 3) := B.ds (B.bb p.2.1 p.2.2) p.1 z
  let P₃ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.A p.1.succ z m.succ p.2.1.succ * B.bb m p.2.2 z
  let P₄ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.A p.1.succ z m.succ p.2.2.succ * B.bb p.2.1 m z
  have ha : 0 ≤ len B.aa z := arrayNorm_nonneg _
  have hr : 0 ≤ len B.spatial z := arrayNorm_nonneg _
  have hd : 0 ≤ len (B.d B.temporal) z := arrayNorm_nonneg _
  have hb : arrayNorm b ≤ _ := B.bb_len
  have h₁ : arrayNorm P₁ = len B.aa z * arrayNorm b := arrayNorm_product (fun i => B.aa i z) b
  have h₂ : arrayNorm P₂ ≤ _ := B.dbb_len hz
  have h₃ : arrayNorm P₃ ≤ len B.spatial z * arrayNorm b :=
    (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 => ((p.1,p.2.1),p.2.2))
      (Equiv.prodAssoc _ _ _).symm.injective _).trans ((arrayNorm_contract
        (fun p : (Fin 3 × Fin 3) × Fin 3 => B.A p.1.1.succ z p.2.succ p.1.2.succ) b).trans
          (mul_le_mul_of_nonneg_right B.rotation_len (arrayNorm_nonneg _)))
  have hs : arrayNorm (fun p : Fin 3 × Fin 3 => B.bb p.2 p.1 z) ≤ arrayNorm b :=
    arrayNorm_injective Prod.swap_injective b
  have h₄ : arrayNorm P₄ ≤ len B.spatial z * arrayNorm b :=
    (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 => ((p.1,p.2.2),p.2.1))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)) _).trans ((arrayNorm_contract
          (fun p : (Fin 3 × Fin 3) × Fin 3 => B.A p.1.1.succ z p.2.succ p.1.2.succ)
            fun p : Fin 3 × Fin 3 => B.bb p.2 p.1 z).trans
              (mul_le_mul B.rotation_len hs (arrayNorm_nonneg _) hr))
  have he : (fun p : Fin 3 × Fin 3 × Fin 3 => B.dentry (B.entry (B.hess B.n)) p.1 p.2.1 p.2.2 z) =
      fun p => B.n z * (P₁ p + P₂ p - P₃ p - P₄ p) :=
    funext fun p => B.third_lapse hz p.1 p.2.1 p.2.2
  rw [B.third_len B.lapse_smooth ht x,he]
  refine (B.lapse_scale hz _).trans ?_
  have h₅ := arrayNorm_three (fun p => P₁ p + P₂ p) P₃ P₄
  have h₆ := arrayNorm_sum P₁ P₂
  have h₇ := mul_le_mul_of_nonneg_left hb (add_nonneg ha (mul_nonneg zero_le_two hr))
  have h₈ := mul_nonneg (mul_nonneg ha ha) (add_nonneg hr ha)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end Leaf

end Curvature.Optical.Lapse.Data
