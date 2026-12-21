import Curvature.Wave.TimeMultipliers
import Curvature.Wave.System.Speed

/-!
# Smooth bounded coefficients on Euclidean space

Definition 18.21 (`st:fm020-2:euclidean-coefficients`). Use the
Euclidean operator norm also for the nonsymmetric lower-order term.
The spatial speed is the sum of the individual suprema. The mixed
bound is a maximum over fields and multi-indices of a fixed order
or less.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.System
open Sobolev

variable {d q : ℕ}

structure Bounded (S : System d q) (T lam Λ : ℝ) : Prop where
  time : 0 < T
  positive : 0 < lam
  order : lam ≤ Λ
  A₀_smooth : ContDiffOn ℝ ∞ S.A₀ (slab T)
  A_smooth : ∀ j, ContDiffOn ℝ ∞ (S.A j) (slab T)
  B_smooth : ContDiffOn ℝ ∞ S.B (slab T)
  A₀_bounded : BoundedMixed T S.A₀
  A_bounded : ∀ j, BoundedMixed T (S.A j)
  B_bounded : BoundedMixed T S.B
  A₀_sym : ∀ p ∈ slab T, IsSelfAdjoint (S.A₀ p)
  A_sym : ∀ j p, p ∈ slab T → IsSelfAdjoint (S.A j p)
  coercive : ∀ p ∈ slab T, S.CoerciveAt lam Λ p

def coefficient (S : System d q) : Option (Option (Fin d)) → Point d → Operator q
  | none => S.B
  | some none => S.A₀
  | some (some j) => S.A j

def supremum (T : ℝ) (a : Point d → Operator q) :=
  sSup ((fun z => ‖a z‖) '' slab T)

def speed (S : System d q) (T lam : ℝ) : ℝ :=
  lam⁻¹ * ∑ j, supremum T (S.A j)

def M (S : System d q) (T : ℝ) (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k =>
    (indices (d+1) m).sup' ⟨0,by simp⟩ fun α =>
      supremum T (mixedPartial T α (S.coefficient k))

namespace Bounded
variable {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)

def a₀ (m : ℕ) (t : ℝ) : smoothBounded d m (Operator q) :=
  h.A₀_bounded.curve h.time h.A₀_smooth m 0 t

def a (j : Fin d) (m : ℕ) (t : ℝ) : smoothBounded d m (Operator q) :=
  (h.A_bounded j).curve h.time (h.A_smooth j) m 0 t

def b (m : ℕ) (t : ℝ) : smoothBounded d m (Operator q) :=
  h.B_bounded.curve h.time h.B_smooth m 0 t

include h

theorem bounded (k : Option (Option (Fin d))) : BoundedMixed T (S.coefficient k) := by
  rcases k with _|(_|j)
  · exact h.B_bounded
  · exact h.A₀_bounded
  · exact h.A_bounded j

theorem bddAbove (k : Option (Option (Fin d))) (α : MultiIndex (d+1)) :
    BddAbove ((fun z => ‖mixedPartial T α (S.coefficient k) z‖) '' slab T) := by
  obtain ⟨C,hC⟩ := h.bounded k α
  exact ⟨C,by rintro _ ⟨z,hz,rfl⟩; exact hC z hz⟩

theorem mixed_le (k : Option (Option (Fin d))) {m : ℕ} {α : MultiIndex (d+1)}
    (ha : α ∈ indices (d+1) m) {p : Point d} (hp : p ∈ slab T) :
    ‖mixedPartial T α (S.coefficient k) p‖ ≤ S.M T m := by
  refine (le_csSup (h.bddAbove k α) (mem_image_of_mem _ hp)).trans ?_
  unfold M
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ k))
  exact Finset.le_sup' (fun β => supremum T (mixedPartial T β (S.coefficient k))) ha

theorem M_nonneg (m : ℕ) : 0 ≤ S.M T m :=
  (norm_nonneg _).trans (h.mixed_le none (m := m) (α := 0) (by simp)
    (p := (0,0)) (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.time.le⟩))

theorem speed_bound {p : Point d} (hp : p ∈ slab T) : S.SpeedAt (S.speed T lam) p := by
  have ha (j) : ‖S.A j p‖ ≤ supremum T (S.A j) := by
    have hu := h.bddAbove (some (some j)) 0
    rw [mixedPartial_zero] at hu
    exact le_csSup hu (mem_image_of_mem _ hp)
  have hv := Finset.sum_nonneg (s := Finset.univ) fun j _ => (norm_nonneg _).trans (ha j)
  apply speed_of_operator_bound (h.coercive p hp) (mul_nonneg (inv_nonneg.mpr h.positive.le) hv)
  rw [← mul_assoc, mul_inv_cancel₀ h.positive.ne',one_mul]
  exact Finset.sum_le_sum fun i _ => ha i

theorem field_bound (k : Option (Option (Fin d))) {m s : ℕ} (hm : m ≤ s) (ht : t ∈ Icc 0 T)
    (hs : ContDiffOn ℝ ∞ (S.coefficient k) (slab T)) :
    ‖(h.bounded k).curve h.time hs m 0 t‖ ≤ S.M T s := by
  apply ((h.bounded k).curve_norm_le h.time hs m 0 ht).mpr
  intro α x
  exact h.mixed_le k (by rw [mem_indices,mixedIndex_sum,zero_add]; exact
    (mem_indices.mp α.property).trans hm) (p := (t,x)) ht

theorem a₀_bound {m s : ℕ} (hm : m ≤ s) (ht : t ∈ Icc 0 T) : ‖h.a₀ m t‖ ≤ S.M T s :=
  h.field_bound (some none) hm ht h.A₀_smooth

theorem a_bound (j : Fin d) {m s : ℕ} (hm : m ≤ s) (ht : t ∈ Icc 0 T) :
    ‖h.a j m t‖ ≤ S.M T s :=
  h.field_bound (some (some j)) hm ht (h.A_smooth j)

theorem b_bound {m s : ℕ} (hm : m ≤ s) (ht : t ∈ Icc 0 T) : ‖h.b m t‖ ≤ S.M T s :=
  h.field_bound none hm ht h.B_smooth

end Bounded
end Curvature.Wave.System
