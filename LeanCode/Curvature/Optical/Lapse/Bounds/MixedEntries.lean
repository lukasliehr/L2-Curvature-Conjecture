import Curvature.Optical.Lapse.Bounds.Lengths

/-!
# Pointwise bounds for the mixed lapse derivatives

For `st:fd109-1:lapse-mixed`. With `G_i = e_i(Tn)` the two formulas of the commutator lemma give
`|∇Tn| ≤ |TA_0| + (|A|+|A_0|)|a|` and
`|∇²Tn| ≤ |d(TA_0)| + (|A|+|a|)|G| + (|dA|+|dA_0|)|a| + (|A|+|A_0|)|dA_0|` on every leaf.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open Framed (len)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_product arrayNorm_contract)
open Green.LogLapse (P)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint} {t : ℝ}

theorem dTa_len : len (fun i => B.dT (B.aa i)) z ≤ len (B.dt B.temporal) z :=
  arrayNorm_injective (φ := fun i : Fin 3 => ((i.succ,0) : Fin 4 × Fin 4))
    (fun _ _ h => Fin.succ_injective _ (congrArg Prod.fst h)) fun a => B.dt B.temporal a z

theorem ddTa_len : arrayNorm (fun p : Fin 3 × Fin 3 => B.ds (B.dT (B.aa p.2)) p.1 z) ≤
    len (B.d (B.dt B.temporal)) z :=
  arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => ((p.1,p.2.succ,0) : Fin 3 × Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj,and_true] at h
      exact Prod.ext h.1 h.2) fun a => B.d (B.dt B.temporal) a z

/-- The entries `q^j_i` of `A_0`. -/
theorem rate_len : arrayNorm (fun p : Fin 3 × Fin 3 => B.A 0 z p.2.succ p.1.succ) ≤
    len B.temporal z :=
  arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => ((p.2.succ,p.1.succ) : Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj] at h
      exact Prod.ext h.2 h.1) fun a => B.temporal a z

theorem drate_len : arrayNorm (fun p : (Fin 3 × Fin 3) × Fin 3 =>
    B.ds (fun y => B.A 0 y p.2.succ p.1.2.succ) p.1.1 z) ≤ len (B.d B.temporal) z :=
  arrayNorm_injective (φ := fun p : (Fin 3 × Fin 3) × Fin 3 =>
      ((p.1.1,p.2.succ,p.1.2.succ) : Fin 3 × Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj] at h
      exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1) fun a => B.d B.temporal a z

section Slab
variable (hz : z ∈ slab s)
include hz

theorem CC_len : arrayNorm (fun p : Fin 3 × Fin 3 => B.CC p.1 p.2 z) ≤
    len B.spatial z + len B.temporal z :=
  (arrayNorm_sum _ _).trans (add_le_add (B.kk_len hz) B.rate_len)

theorem dkk_entry_len : arrayNorm (fun p : (Fin 3 × Fin 3) × Fin 3 =>
    B.ds (B.kk p.1.2 p.2) p.1.1 z) ≤ len (B.d B.spatial) z := by
  have he : (fun p : (Fin 3 × Fin 3) × Fin 3 => B.ds (B.kk p.1.2 p.2) p.1.1 z) =
      fun p => -B.d B.spatial (p.1.1,(p.1.2,0,p.2.succ)) z :=
    funext fun p => B.ds_kk hz p.1.1 p.1.2 p.2
  rw [he,arrayNorm_neg]
  exact arrayNorm_injective (φ := fun p : (Fin 3 × Fin 3) × Fin 3 =>
      ((p.1.1,p.1.2,0,p.2.succ) : Fin 3 × Fin 3 × Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj,true_and] at h
      exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2) fun a => B.d B.spatial a z

theorem dCC_len : arrayNorm (fun p : (Fin 3 × Fin 3) × Fin 3 => B.ds (B.CC p.1.2 p.2) p.1.1 z) ≤
    len (B.d B.spatial) z + len (B.d B.temporal) z := by
  have he : (fun p : (Fin 3 × Fin 3) × Fin 3 => B.ds (B.CC p.1.2 p.2) p.1.1 z) = fun p =>
      B.ds (B.kk p.1.2 p.2) p.1.1 z + B.ds (fun y => B.A 0 y p.2.succ p.1.2.succ) p.1.1 z :=
    funext fun p => B.ds_add (B.kk_smooth _ _) (B.A_smooth _ _ _) hz _
  rw [he]
  exact (arrayNorm_sum _ _).trans (add_le_add (B.dkk_entry_len hz) B.drate_len)

theorem mixed_len : len (B.ds (B.dT B.n)) z ≤
    len (B.dt B.temporal) z + (len B.spatial z + len B.temporal z) * len B.aa z := by
  let u (i : Fin 3) := B.dT (B.aa i) z
  let v (i : Fin 3) := ∑ j : Fin 3, B.CC i j z * B.aa j z
  have he : (fun i => B.ds (B.dT B.n) i z) = fun i => B.n z * (u i - v i) :=
    funext fun i => B.lapse_mixed hz i
  have hv : arrayNorm v ≤ (len B.spatial z + len B.temporal z) * len B.aa z :=
    (arrayNorm_vector (fun p : Fin 3 × Fin 3 => B.CC p.1 p.2 z) fun j => B.aa j z).trans
      (mul_le_mul_of_nonneg_right (B.CC_len hz) (arrayNorm_nonneg _))
  rw [len,he]
  exact (B.lapse_scale hz _).trans ((arrayNorm_two u v).trans (add_le_add B.dTa_len hv))

end Slab

section Leaf
variable (ht : t ∈ Icc 0 s) (x : X)

/-- The pointwise bound of the Hessian of `Tn`. -/
theorem mixed_hessian_le : P (B.leaf_riemannian ht) (fun y => B.dT B.n (t,y)) x ≤
    len (B.d (B.dt B.temporal)) (t,x) +
      (len B.spatial (t,x) + len B.aa (t,x)) * len (B.ds (B.dT B.n)) (t,x) +
        (len (B.d B.spatial) (t,x) + len (B.d B.temporal) (t,x)) * len B.aa (t,x) +
          (len B.spatial (t,x) + len B.temporal (t,x)) * len (B.d B.temporal) (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  set z : ChartPoint := (t,x)
  let G (i : Fin 3) := B.ds (B.dT B.n) i z
  let P₁ (p : Fin 3 × Fin 3) := B.aa p.1 z * G p.2
  let P₂ (p : Fin 3 × Fin 3) := ∑ j : Fin 3, B.A p.1.succ z j.succ p.2.succ * G j
  let Q₁ (p : Fin 3 × Fin 3) := B.ds (B.dT (B.aa p.2)) p.1 z
  let Q₂ (p : Fin 3 × Fin 3) := ∑ j : Fin 3, B.ds (B.CC p.2 j) p.1 z * B.aa j z
  let Q₃ (p : Fin 3 × Fin 3) := ∑ j : Fin 3, B.CC p.2 j z * B.ds (B.aa j) p.1 z
  have ha : 0 ≤ len B.aa z := arrayNorm_nonneg _
  have hG : 0 ≤ len (B.ds (B.dT B.n)) z := arrayNorm_nonneg _
  have he : (fun p : Fin 3 × Fin 3 => B.entry (B.hess (B.dT B.n)) p.1 p.2 z) =
      fun p => (P₁ p - P₂ p) + B.n z * (Q₁ p - Q₂ p - Q₃ p) := funext fun p =>
    ((B.hess_entry (B.dT_smooth B.lapse_smooth) hz p.1 p.2).trans (B.hessian_entries
      (B.dT_smooth B.lapse_smooth) ht x p.1 p.2).symm).trans (B.lapse_mixed_hessian ht x p.1 p.2)
  have h₁ : arrayNorm P₁ = len B.aa z * len (B.ds (B.dT B.n)) z :=
    arrayNorm_product (fun i => B.aa i z) G
  have h₂ : arrayNorm P₂ ≤ len B.spatial z * len (B.ds (B.dT B.n)) z :=
    (arrayNorm_vector (fun p : (Fin 3 × Fin 3) × Fin 3 => B.A p.1.1.succ z p.2.succ p.1.2.succ)
      G).trans (mul_le_mul_of_nonneg_right B.rotation_len hG)
  have h₃ : arrayNorm Q₁ ≤ len (B.d (B.dt B.temporal)) z := B.ddTa_len
  have h₄ : arrayNorm Q₂ ≤ (len (B.d B.spatial) z + len (B.d B.temporal) z) * len B.aa z :=
    (arrayNorm_vector (fun p : (Fin 3 × Fin 3) × Fin 3 => B.ds (B.CC p.1.2 p.2) p.1.1 z)
      fun j => B.aa j z).trans (mul_le_mul_of_nonneg_right (B.dCC_len hz) ha)
  have hd : arrayNorm (fun p : Fin 3 × Fin 3 => B.ds (B.aa p.1) p.2 z) ≤ len (B.d B.temporal) z :=
    (arrayNorm_injective Prod.swap_injective fun p : Fin 3 × Fin 3 => B.ds (B.aa p.2) p.1 z).trans
      B.daa_len
  have h₅ : arrayNorm Q₃ ≤ (len B.spatial z + len B.temporal z) * len (B.d B.temporal) z :=
    (arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => (p.2,p.1)) Prod.swap_injective _).trans
      ((arrayNorm_contract (fun p : Fin 3 × Fin 3 => B.CC p.1 p.2 z)
        fun p : Fin 3 × Fin 3 => B.ds (B.aa p.1) p.2 z).trans
          (mul_le_mul (B.CC_len hz) hd (arrayNorm_nonneg _)
            (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))))
  rw [B.hessian_len (B.dT_smooth B.lapse_smooth) ht x,he]
  have h₆ := arrayNorm_sum (fun p => P₁ p - P₂ p) fun p => B.n z * (Q₁ p - Q₂ p - Q₃ p)
  have h₇ := arrayNorm_two P₁ P₂
  have h₈ := B.lapse_scale hz fun p => Q₁ p - Q₂ p - Q₃ p
  have h₉ := arrayNorm_three Q₁ Q₂ Q₃
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

end Leaf

end Curvature.Optical.Lapse.Data
