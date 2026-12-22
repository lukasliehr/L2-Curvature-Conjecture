import Curvature.Initial.HorizontalGraph.Fields
import Curvature.Initial.Continuity.Transport.Algebra

/-!
# Changing the Cartesian axes of planar multipliers

For `st:fd062-2:products` combine the operators on the horizontal
Fourier classes before applying them. The real scalar coefficients
are constant along each plane and bounded by one. This argument
works equally for the negative orders.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.HorizontalGraph
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope metric horizontal)
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box)
open ForcedStrip (Phase)
open HorizontalCalculus (Coeff LeafData symbols)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Norms (Represents)
open PlanarMultipliers (Action)
open IncomingMultipliers (Bound embed)

theorem enlarge {K L : ℝ} {m : Plane → ℝ} (h : Coeff m K) (hkl : K ≤ L) :
    Coeff m L := ⟨h.1,fun r hr => (h.2 r hr).elim fun a => a.enlarge hkl⟩

theorem of_bound {K J : ℝ} {m : Plane → ℝ} (h : Bound m K J) :
    Coeff m K := ⟨h.smooth,h.action⟩

theorem combination {ι : Type} [Fintype ι] {K : ℝ} {m : ι → Plane → ℝ}
    (hm : ∀ i, Coeff (m i) K) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    Coeff (fun y => ∑ i, c i * m i y) (Fintype.card ι * K) := by
  refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (hm i).1,fun r hr => ?_⟩
  let A (i) := Classical.choice ((hm i).2 r hr)
  refine ⟨∑ i, (c i : ℂ) • (A i).op,?_,?_⟩
  · refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => K)
      fun i _ => ?_).trans_eq (by simp))
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (A i).bound
  intro f v hf hv
  have he := Represents.sum (fun i => (A i).l2 hf hv) (fun i => (c i : ℂ))
  simp only [embed,Pi.mul_def,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc,
    _root_.sum_apply,_root_.smul_apply] at he ⊢
  exact he

theorem entry {Q : Mat 3} (hQ : Qᵀ * Q = 1) (i j : Fin 3) : |Q i j| ≤ 1 := by
  rw [← Continuity.Transport.column Q j i]
  exact (PiLp.norm_apply_le (euclideanOperator Q (axis j)) i).trans_eq (by rw [Local.norm_map hQ,Sobolev.norm_axis])

theorem vector {Q : Mat 3} (hQ : Qᵀ * Q = 1) {K : ℝ} {v : Plane → Ambient}
    (hv : ∀ j, Coeff (fun y => v y j) K) (i : Fin 3) :
    Coeff (fun y => euclideanOperator Q (v y) i) (3*K) := by
  have h := combination (m := fun j y => v y j) hv (Q i) (entry hQ i)
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using! h

theorem matrix {Q : Mat 3} (hQ : Qᵀ * Q = 1) {K : ℝ} {V : Plane → Mat 3}
    (hv : ∀ i j, Coeff (fun y => V y i j) K) (i j : Fin 3) :
    Coeff (fun y => (Q * V y * Qᵀ) i j) (9*K) := by
  let m := fun t : Fin 3 × Fin 3 => fun y => V y t.1 t.2
  let c := fun t : Fin 3 × Fin 3 => Q i t.1 * Q j t.2
  have hc (t) : |c t| ≤ 1 := by
    unfold c
    rw [abs_mul]
    exact (mul_le_mul (entry hQ i _) (entry hQ j _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have he (y) : (Q * V y * Qᵀ) i j = ∑ t, c t * m t y := by
    have hh := Continuity.Transport.product_entry Qᵀ (V y) i j
    simp only [transpose_transpose,Matrix.transpose_apply] at hh
    simp only [hh,c,m,Fintype.sum_prod_type,mul_assoc]
  simp_rw [he]
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    show (3:ℝ)*3=9 by norm_num] using combination (m := m) (fun t => hv t.1 t.2) c hc

theorem matrix_eq (Q : Mat 3) (hQ : Qᵀ * Q = 1) (g : Field) (x : Ambient) :
    g (euclideanOperator Q x) = Q * rotate Q g x * Qᵀ := by
  have ht := mul_eq_one_comm.mp hQ
  rw [rotate,← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,ht,Matrix.one_mul,
    Matrix.mul_assoc,ht,Matrix.mul_one]

theorem matrix_inv (Q : Mat 3) (hQ : Qᵀ * Q = 1) (g : Field) (x : Ambient) :
    (g (euclideanOperator Q x))⁻¹ = Q * (rotate Q g x)⁻¹ * Qᵀ := by
  rw [matrix_eq Q hQ g x]
  have h := Continuity.Transport.inverse (P := Qᵀ)
    (by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ) (rotate Q g x)
  simpa only [transpose_transpose] using h

end Curvature.Initial.HorizontalGraph
