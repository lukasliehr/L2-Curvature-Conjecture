import Curvature.Initial.Local.Maximal.Continue

/-!
# The three finite-endpoint alternatives

Corollary 44.5(b). The sixth-order supremum is extended real.
Both real extrema are taken on the same half-open interval and
have nonempty domains. No terminal slice enters the bounds.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane strip)
open Parabolic.Continuation (domain ε₀)

variable {a b R : ℝ} {g k : Field} {r₀ : Plane → ℝ}
    (u : Maximal g k a r₀ ↑b)

def sixth := ⨆ t ∈ Ico a b, ‖u.solution.path.order 6 t‖ₑ

def speeds : Set ℝ := u.solution.dt '' strip (Ico a b)

def slopes : Set ℝ := (fun z => ‖Graph.slope u.solution.f z‖) '' strip (Ico a b)

theorem alternatives_of_restart (D : Prepared R g k) (hr : Restart g k) :
    u.sixth = ⊤ ∨ sInf u.speeds = 0 ∨ sSup u.slopes = ε₀ := by
  have hh : (a,(0:Plane)) ∈ strip (Ico a b) :=
    ⟨left_mem_Ico.mpr (WithTop.coe_lt_coe.mp u.solution.span),mem_univ _⟩
  have hn : (strip (Ico a b)).Nonempty := ⟨_,hh⟩
  have hv : 0 ≤ sInf u.speeds := by
    refine le_csInf (hn.image _) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (u.speed _ ⟨hz.1.1,WithTop.coe_lt_coe.mpr hz.1.2⟩ z.2).le
  have hs : sSup u.slopes ≤ ε₀ := by
    refine csSup_le (hn.image _) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (u.slope _ ⟨hz.1.1,WithTop.coe_lt_coe.mpr hz.1.2⟩ z.2).le
  by_cases hk : u.sixth = ⊤
  · exact Or.inl hk
  rcases hv.eq_or_lt with he|hc
  · exact Or.inr (Or.inl he.symm)
  rcases hs.eq_or_lt with he|hP
  · exact Or.inr (Or.inr he)
  exfalso
  refine u.contradiction D hr (K := u.sixth.toReal) hc hP ?_ ?_ ?_
  · intro t ht
    rw [← ENNReal.ofReal_le_iff_le_toReal hk,ofReal_norm]
    exact le_iSup₂_of_le t ht le_rfl
  · intro t ht y
    refine le_csSup ?_ (show ‖Graph.slope u.solution.f (t,y)‖ ∈ u.slopes from
      ⟨(t,y),⟨ht,mem_univ _⟩,rfl⟩)
    refine ⟨ε₀,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (u.slope _ ⟨hz.1.1,WithTop.coe_lt_coe.mpr hz.1.2⟩ z.2).le
  · intro t ht y
    refine csInf_le ?_ (show u.solution.dt (t,y) ∈ u.speeds from
      ⟨(t,y),⟨ht,mem_univ _⟩,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (u.speed _ ⟨hz.1.1,WithTop.coe_lt_coe.mpr hz.1.2⟩ z.2).le

end Curvature.Initial.Local.Maximal
