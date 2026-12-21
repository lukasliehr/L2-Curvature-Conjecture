import Curvature.Parabolic.Continuation.Weighted.Comparison
import Curvature.Parabolic.Continuation.Weighted.Product

/-!
# Weighted derivatives of incoming graphs

Proposition 21.16 (`sc:paracont:weighted`). For every mixed
derivative we obtain uniform pointwise decay and uniform bounds
in the integer spatial norms of the weighted function. The final
two suprema use extended nonnegative reals, including for an
empty compact parameter set.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Weighted

open Graph (Plane)
open Weight (power)
open Pointwise (Point strip)
open Sobolev (indices MultiIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b R : ℝ} {K P : Set E} {r : Point E → ℝ} {n : ℕ}

def Uniform (a b : ℝ) (P : Set E) (G : Point E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ P → ∀ q : ℝ, 0 ≤ q → ∀ m : ℕ,
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ p ∈ K, ∀ t ∈ Icc a b,
      integerNorm m (weightedSlice q G p t) ≤ B

omit [NormedSpace ℝ E] in
theorem uniform_of_bound {G : Point E → ℝ}
    (h : ∀ K : Set E, IsCompact K → K ⊆ P → ∀ q : ℝ, 0 ≤ q → ∀ ν : MultiIndex 2,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ t ∈ Icc a b, ∀ x,
        |spatialPartial ν (weightedSlice q G p t) x| ≤ C * power (-2) x) :
    Uniform a b P G := by
  intro K hk hK q hq m
  choose C hC hc using h K hk hK q hq
  let L (ν : MultiIndex 2) := eLpNorm (C ν • power (-2)) 2 volume
  have hL (ν : MultiIndex 2) : L ν ≠ ⊤ := (majorant.const_smul (C ν)).2.ne
  refine ⟨(∑ ν ∈ indices 2 m, L ν ^ 2) ^ (1/2:ℝ),
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_,?_⟩
  · exact (ENNReal.sum_lt_top.mpr fun ν _ => (ENNReal.pow_ne_top (hL ν)).lt_top).ne
  intro p hp t ht
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine Finset.sum_le_sum fun ν _ => pow_le_pow_left₀ (by exact bot_le) ?_ 2
  exact eLpNorm_mono_real (fun x => hc ν p hp t ht x)

/-- Mixed coordinate bounds suffice for all the directional evaluations
used in the proof. In particular no uniform operator norm is assumed. -/
theorem Incoming.of_coordinates {k : ℕ} (e : Module.Basis (Fin k) ℝ (Point E))
    (hab : a < b) (ho : IsOpen P) (hs : ContDiffOn ℝ ∞ r (strip a b P))
    (hb : ∀ K : Set E, IsCompact K → K ⊆ P → ∀ α : MultiIndex k,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ strip a b K,
        ‖Mixed.derivsWithin e α r (strip a b P) x‖ ≤ C)
    (hz : ∀ p ∈ P, ∀ y, r (p,a,y) = 0)
    (hu : ∀ p ∈ P, ∃ (g k : Graph.Field) (lo hi : ℝ), Data R lo hi g k ∧
      ∃ u : ClosedSolution g k a b, EqOn (fun z => r (p,z)) u.r (Graph.strip (Icc a b))) :
    Incoming a b R P r :=
  ⟨hab,ho,hs,Decay.bounded_of_coordinates hab ho hs e hb,hz,hu⟩

variable [FiniteDimensional ℝ E]

theorem Incoming.jets (h : Incoming a b R P r) (n : ℕ) (v : Fin n → Point E) :
    Decay.Rapid a b P (Decay.jet a b P r v) ∧ Uniform a b P (Decay.jet a b P r v) :=
  ⟨Decay.jets h.lt h.open_set h.smooth h.bounded h.rapid n v,
    uniform_of_bound fun _ hk hK _ hq ν =>
      partial_bound h.lt h.open_set h.smooth h.bounded h.rapid v hk hK hq ν⟩

theorem Incoming.mixed (h : Incoming a b R P r) {k : ℕ} (e : Fin k → Point E)
    (α : MultiIndex k) :
    Decay.Rapid a b P (Mixed.derivsWithin e α r (strip a b P)) ∧
      Uniform a b P (Mixed.derivsWithin e α r (strip a b P)) :=
  h.jets _ ((Mixed.word α).map e).get

theorem Incoming.suprema (h : Incoming a b R P r) {k : ℕ} (e : Fin k → Point E)
    (α : MultiIndex k) (hk : IsCompact K) (hK : K ⊆ P) {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    let G := Mixed.derivsWithin e α r (strip a b P)
    (⨆ z ∈ strip a b K, ENNReal.ofReal (power q z.2.2 * ‖G z‖)) +
      (⨆ p ∈ K, ⨆ t ∈ Icc a b, integerNorm m (weightedSlice q G p t)) < ⊤ := by
  obtain ⟨h₁,h₂⟩ := h.mixed e α
  obtain ⟨C,_,hc⟩ := h₁ K hk hK q hq
  obtain ⟨B,hB,hb⟩ := h₂ K hk hK q hq m
  refine lt_of_le_of_lt (add_le_add ?_ ?_)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top (r := C),hB⟩)
  · exact iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (hc z hz)
  · exact iSup₂_le fun p hp => iSup₂_le fun t ht => hb p hp t ht

end Curvature.Parabolic.Continuation.Weighted
