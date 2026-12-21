import Curvature.Parabolic.Pointwise.Joint
import Curvature.Analysis.MixedProduct.Within

/-!
# Pointwise regularity of Sobolev paths

Lemma 20.13 (`st:fd022-1:graph-pointwise`). Any fixed list of full
ambient directions gives another family of the same kind after
differentiation. The compact parameter set and closed time interval
thus control every mixed derivative on the entire plane.
-/

open Set Filter MeasureTheory
open scoped Real Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Pointwise
open Sobolev (Domain Hs axis directional)
open CurveIntegral (extend)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} {P : Set E}

open Sobolev (MultiIndex coordinateDirections)
namespace Family
variable (F : Family hab P) {p : E} {t : ℝ}


def shift (l : ℕ) : Family hab P where
  open_set := F.open_set
  V i := F.V (l+i)
  smooth i := F.smooth (l+i)
  common i := F.common (l+i)
  deriv i := F.deriv (l+i)

theorem shift_value (l : ℕ) (z : Point E) : (F.shift l).value z = F.timeValue l z := rfl

theorem spatial_exists (l : ℕ) (w : List (Fin 2)) :
    ∃ G : Family hab P, ∀ p ∈ P, ∀ t y,
      directional (w.map axis) (fun x => F.timeValue l (p,t,x)) y = G.value (p,t,y) := by
  induction w with
  | nil => exact ⟨F.shift l,fun _ _ _ _ => rfl⟩
  | cons i w ih =>
    obtain ⟨G,hG⟩ := ih
    refine ⟨G.spatial i,fun p hp t y => ?_⟩
    rw [List.map_cons,directional,funext (hG p hp t)]
    exact G.spatialPart_axis hp t y i

theorem spatial_bound {K : Set E} (hk : IsCompact K) (hs : K ⊆ P) (l : ℕ)
    (α : MultiIndex 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip a b K,
      ‖directional (coordinateDirections α)
        (fun y => F.timeValue l (z.1,z.2.1,y)) z.2.2‖ ≤ B := by
  obtain ⟨G,hG⟩ := F.spatial_exists l (Mixed.word α)
  obtain ⟨B,hB,hb⟩ := G.value_bound hk hs
  refine ⟨B,hB,fun z hz => ?_⟩
  rw [← Mixed.derivs_axis,Mixed.derivs,hG _ (hs hz.1)]
  exact hb _ hz

variable [FiniteDimensional ℝ E]

theorem iterated (n : ℕ) (v : Fin n → Point E) :
    ∃ G : Family hab P, ∀ z ∈ strip a b P,
      iteratedFDerivWithin ℝ n F.value (strip a b P) z v = G.value z := by
  induction n generalizing F with
  | zero => exact ⟨F,fun _ _ => iteratedFDerivWithin_zero_apply _⟩
  | succ n ih =>
    let w := v (Fin.last n)
    have hc : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ F.value (strip a b P) z)
        (strip a b P) :=
      F.joint.fderivWithin F.unique (by simp)
    have he : EqOn (fun z => fderivWithin ℝ F.value (strip a b P) z w)
        (F.direction w).value (strip a b P) := by
      intro z hz
      exact (DFunLike.congr_fun (F.full_eq hz) w).trans (F.full_apply hz w)
    obtain ⟨G,hG⟩ := ih (F.direction w) (Fin.init v)
    refine ⟨G,fun z hz => ?_⟩
    rw [iteratedFDerivWithin_succ_apply_right F.unique hz,
      ← iteratedFDerivWithin_clm_apply_const_apply F.unique hc
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) hz,
      iteratedFDerivWithin_congr he hz]
    exact hG z hz

theorem bounded {K : Set E} (hk : IsCompact K) (hs : K ⊆ P)
    (n : ℕ) (v : Fin n → Point E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip a b K,
      ‖iteratedFDerivWithin ℝ n F.value (strip a b P) z v‖ ≤ B := by
  obtain ⟨G,hG⟩ := F.iterated n v
  obtain ⟨B,hB,hb⟩ := G.value_bound hk hs
  refine ⟨B,hB,fun z hz => ?_⟩
  rw [hG z ⟨hs hz.1,hz.2⟩]
  exact hb z hz

theorem mixed {K : Set E} (hk : IsCompact K) (hs : K ⊆ P)
    {d : ℕ} (e : Fin d → Point E) (α : MultiIndex d) :
    ContinuousOn (Mixed.derivsWithin e α F.value (strip a b P)) (strip a b P) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip a b K,
      ‖Mixed.derivsWithin e α F.value (strip a b P) z‖ ≤ B :=
  ⟨Mixed.continuousOn_derivsWithin _ _ F.unique F.joint,
    F.bounded hk hs _ ((Mixed.word α).map e).get⟩

end Family
end Curvature.Parabolic.Pointwise
