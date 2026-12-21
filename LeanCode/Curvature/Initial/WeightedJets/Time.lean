import Curvature.Parabolic.Continuation.Weighted.Comparison
import Curvature.Parabolic.Continuation.Weighted.Jets
import Curvature.Parabolic.Continuation.Sobolev

/-!
# Time derivatives of spatial jets on the compact strip

Lemma `st:x3-067:weighted-jets`. Prepend a time direction to
the jet of a spatial partial. Restrict its differential to the
entire closed time interval to retain both endpoint derivatives.
-/

open Filter Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.WeightedJets

open Parabolic
open Parabolic.Graph (Plane Label)
open Parabolic.Pointwise (strip Point)
open Parabolic.Continuation
open Parabolic.Continuation.Weighted (Incoming smooth_jet extra_directions power_cancel)
open Sobolev (MultiIndex Domain axis)

abbrev E := Domain 0

def derivative (a b : ℝ) (r : Label → ℝ) (j : ℕ) (β : MultiIndex 2) (t : ℝ) (y : Plane) :=
  iteratedDerivWithin j (fun s => Mixed.derivs axis β (fun x => r (s,x)) y) (Icc a b) t

variable {a b R : ℝ} {r : Point E → ℝ}
    (h : Incoming a b R univ r)
include h

theorem time_step {n : ℕ} (v : Fin n → Point E) {t : ℝ} (ht : t ∈ Icc a b) (y : Plane) :
    HasDerivWithinAt (fun s => Decay.jet a b univ r v (0,s,y))
      (Decay.jet a b univ r (Fin.cons (0,1,0) v) (0,t,y)) (Icc a b) t := by
  have hm (s : ℝ) (hs : s ∈ Icc a b) : ((0:E),s,y) ∈ strip a b univ :=
    ⟨mem_univ _,hs,mem_univ _⟩
  have hd := ((smooth_jet h.lt h.open_set h.smooth v).differentiableOn (by simp) _
    (hm t ht)).hasFDerivWithinAt
  have hf := (hasDerivAt_const t (0:E)).prodMk
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  rw [← Decay.jet_derivative (Decay.unique h.lt h.open_set) h.smooth v (hm t ht) hd (0,1,0)]
  exact hd.comp_hasDerivWithinAt t hf.hasDerivWithinAt hm

theorem realization (j : ℕ) (β : MultiIndex 2) :
    ∃ (n : ℕ) (v : Fin n → Point E), ∀ t ∈ Icc a b, ∀ y,
      derivative a b (fun w => r (0,w)) j β t y = Decay.jet a b univ r v (0,t,y) := by
  induction j with
  | zero =>
    obtain ⟨n,v,hv⟩ := extra_directions h.lt h.open_set h.smooth
      (Fin.elim0 : Fin 0 → Point E) ((Mixed.word β).map axis)
    refine ⟨n,v,fun t ht y => ?_⟩
    rw [derivative,iteratedDerivWithin_zero]
    exact congrFun (hv 0 (mem_univ _) t ht) y
  | succ j ih =>
    obtain ⟨n,v,hv⟩ := ih
    refine ⟨n+1,Fin.cons (0,1,0) v,fun t ht y => ?_⟩
    rw [derivative,iteratedDerivWithin_succ]
    exact ((time_step h v ht y).congr (fun s hs => hv s hs y) (hv t ht y)).derivWithin
      (uniqueDiffOn_Icc h.lt t ht)

theorem decay (j m : ℕ) (β : MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ y,
      |derivative a b (fun w => r (0,w)) j β t y| ≤ C * Weight.power (-(m:ℝ)) y := by
  obtain ⟨n,v,hv⟩ := realization h j β
  obtain ⟨C,hC,hb⟩ := Decay.jets h.lt h.open_set h.smooth h.bounded h.rapid n v
    {(0:E)} isCompact_singleton (subset_univ _) m (Nat.cast_nonneg _)
  refine ⟨C,hC,fun t ht y => ?_⟩
  have hh : Weight.power m y * |Decay.jet a b univ r v (0,t,y)| ≤ C :=
    hb (0,t,y) ⟨rfl,ht,mem_univ _⟩
  rw [hv t ht y,Weight.power,Real.rpow_neg (Weight.pos _).le,← div_eq_mul_inv]
  exact (le_div_iff₀' (Weight.power_pos (m:ℝ) y)).mpr hh

end Curvature.Initial.WeightedJets
