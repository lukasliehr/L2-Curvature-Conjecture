import Curvature.Optical.Planar.Graph

/-!
# Scalarization in the coordinate measure

Lemma 71.6 (`st:planar:scalarization`). The two leaf Hilbert spaces
carry area measure. The displayed derivative estimates instead use
Lebesgue measure on the components in an orthonormal frame. Keep
the derivative covector slot in that frame as well.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X)
open Sharp.Frame
open Sobolev (L2Class axis Hs)
open Heat.Plane (Comparable)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K s T t : ℝ} {r : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 800000

def firstCost (K : ℝ) (r : ℕ) := √K * orderOne K r

theorem firstCost_pos (hK : 0 < K) (r : ℕ) : 0 < firstCost K r := by
  unfold firstCost orderOne
  positivity

section CoordinateNorm

variable {V : Type*} [NormedAddCommGroup V] {P : Comparable K}

/-- The entries here already include the isometry of every covariant
slot, so only the measure changes. -/
def dxNorm (P : Comparable K) (u : Lp V 2 P.μ) := (eLpNorm (⇑u) 2 volume).toReal

theorem dxNorm_bounds (P : Comparable K) (u : Lp V 2 P.μ) :
    ‖u‖ ≤ √K * dxNorm P u ∧ dxNorm P u ≤ √K * ‖u‖ := by
  obtain ⟨hl,hu⟩ := Sharp.Frame.leaf_two P (⇑u)
  have he := (Lp.memLp u).2
  have hf := hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he)
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf).ne hl
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he).ne hu
  rw [Lp.norm_def,dxNorm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg K)] using And.intro h₁ h₂

end CoordinateNorm

private theorem sum_bound {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 = b ^ 2 + c ^ 2) : a ≤ b + c := by
  nlinarith [mul_nonneg hb hc]

namespace Scalarization

variable (L : Leaf K)

def dxGradient (u : L.Space r) := dxNorm L.P (L.gradient₁ r u).val

theorem pivot (u : L.Pivot r) :
    (√K)⁻¹ * ‖u‖ ≤ ‖L.read r u‖ ∧ ‖L.read r u‖ ≤ √K * ‖u‖ := by
  refine ⟨(inv_mul_le_iff₀ (Real.sqrt_pos.mpr L.P.pos)).mpr ?_,L.read_bound _ _⟩
  simpa using L.unread_bound r (L.read r u)

theorem graph_bound (u : L.Space r) :
    ‖u‖ ≤ √K * (dxNorm L.P (L.include₁ r u) + dxGradient L u) := by
  rw [mul_add]
  exact (sum_bound (norm_nonneg _) (norm_nonneg _) (L.graph_norm u)).trans
    (add_le_add (dxNorm_bounds L.P (L.include₁ r u)).1
      (dxNorm_bounds L.P (L.gradient₁ r u).val).1)

theorem forward (u : L.Space r) :
    ‖L.weakGradient u‖ ≤ firstCost K r *
      (dxGradient L u + dxNorm L.P (L.include₁ r u)) := by
  have h : ‖L.weakGradient u‖ ≤ ‖L.read₁ r u‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Hs.real_norm_one_sq (Physical.weak (L.read₁ r u))]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine (h.trans (L.read₁_bound _ _)).trans ?_
  rw [firstCost,mul_comm (√K),mul_assoc,add_comm]
  exact mul_le_mul_of_nonneg_left (graph_bound L u) (orderOne_nonneg _ _)

theorem gradient_bound (u : L.Space r) :
    dxGradient L u ≤ √K * ‖u‖ := by
  have he : dxGradient L u ≤ √K * ‖L.gradient₁ r u‖ :=
    (dxNorm_bounds L.P (L.gradient₁ r u).val).2
  exact he.trans (mul_le_mul_of_nonneg_left (graph_gradient_le L u) (Real.sqrt_nonneg _))

private theorem first_le (v : Hs.realSpace 1 2 (ListSpace r)) :
    ‖v‖ ≤ ‖Physical.grad v‖ + ‖Hs.realPhysical zero_le_one v‖ := by
  rw [add_comm]
  exact sum_bound (norm_nonneg _) (norm_nonneg _) (Hs.real_norm_one_sq (Physical.weak v))

private theorem chain {a b c d k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (ha : a ≤ k * b) (hb : b ≤ r * c) (hc : c ≤ d) : a ≤ k * r * d := by
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc hr)) hk)

set_option maxHeartbeats 2100000 in
theorem reverse (v : Hs.realSpace 1 2 (ListSpace r)) :
    dxGradient L ((L.read₁ r).symm v) ≤ firstCost K r *
      (‖Physical.grad v‖ + ‖Hs.realPhysical zero_le_one v‖) := by
  exact chain (Real.sqrt_nonneg K) (orderOne_nonneg K r) (gradient_bound L ((L.read₁ r).symm v))
    (L.unread₁_bound r v) (first_le v)

set_option maxHeartbeats 800000 in
theorem fractional (hs : s ∈ Ioo (0:ℝ) 1) (u : L.Pivot r)
    (v : L2Class 2 (ListSpace r)) :
    Sharp.Euclidean.realSize s (L.read r u) ≤
      ENNReal.ofReal (frameFactor K r s) * (L.pair r).size s u ∧
    (L.pair r).size s ((L.read r).symm v) ≤
      ENNReal.ofReal (frameFactor K r s) * Sharp.Euclidean.realSize s v :=
  ⟨L.fractional_read r hs u,L.fractional_unread r hs v⟩

end Scalarization

theorem Geometry.scalarization (A : Geometry K T) (ht : t ∈ Icc 0 T)
    (r : ℕ) (hs : s ∈ Ioo (0:ℝ) 1) :
    let L := A.leaf t ht
    0 < firstCost K r ∧ 0 < frameFactor K r s ∧
    (∀ u : L.Pivot r, (√K)⁻¹ * ‖u‖ ≤ ‖L.read r u‖ ∧ ‖L.read r u‖ ≤ √K * ‖u‖) ∧
    (∀ u : L.Space r, ‖L.weakGradient u‖ ≤ firstCost K r *
      (Scalarization.dxGradient L u + dxNorm L.P (L.include₁ r u))) ∧
    (∀ v : Hs.realSpace 1 2 (ListSpace r), Scalarization.dxGradient L ((L.read₁ r).symm v) ≤
      firstCost K r * (‖Physical.grad v‖ + ‖Hs.realPhysical zero_le_one v‖)) ∧
    (∀ u : L.Space r, Sobolev.HasWeakGradient ⊤ (L.read r (L.include₁ r u)) (L.weakGradient u)) ∧
    ∀ (u : L.Pivot r) (v : L2Class 2 (ListSpace r)),
      Sharp.Euclidean.realSize s (L.read r u) ≤
        ENNReal.ofReal (frameFactor K r s) * (L.pair r).size s u ∧
      (L.pair r).size s ((L.read r).symm v) ≤
        ENNReal.ofReal (frameFactor K r s) * Sharp.Euclidean.realSize s v :=
  ⟨firstCost_pos (A.P t).pos r,frameFactor_pos (A.P t).pos r hs,Scalarization.pivot _,
    Scalarization.forward _,Scalarization.reverse _,(A.leaf t ht).is_weakGradient,
    Scalarization.fractional _ hs⟩

end Curvature.Optical.Planar
