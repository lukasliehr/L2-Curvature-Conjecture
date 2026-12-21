import Curvature.Einstein.State.Derivatives

/-!
# Time derivatives as all-order spatial fields

For Lemma 27.49 the pointwise within-time derivative is the
representative of the corresponding derivative at every spatial
order. Spatial jet evaluation commutes with these derivatives.

See `st:a15-wave:iteration`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

def timeJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (j : ℕ) (u : Field V) : Field V :=
  fun t x => iteratedDerivWithin j (fun s => u s x) (Icc (-T) T) t

namespace Curve
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T t : ℝ} {k : ℕ∞} {u : Field V}

local notation "I" => (Icc (-T) T)
variable (h : Curve (Icc (-T) T) ⊤ u) (hT : 0 < T)

include hT

theorem timeJet_rep (j m : ℕ) (hm : 2 ≤ m) (ht : t ∈ I) :
    Hs.realRepresentative (iteratedDerivWithin j (h.atOrder m) I t) = timeJet T j u t := by
  have hi := uniqueDiffOn_Icc (show -T < T by linarith)
  funext x
  have H := h.evaluate_derivative hi 0 m (by simpa using hm) j le_top ht x
  have he : jets 0 u = u := funext fun _ => Mixed.derivs_zero _ _
  simpa only [jetMap_apply,Mixed.derivs_zero,he,timeJet] using H

theorem timeJet_ae (j m : ℕ) (ht : t ∈ I) :
    (Hs.realPhysical (Nat.cast_nonneg m) (iteratedDerivWithin j (h.atOrder m) I t) : Domain → V)
      =ᵐ[volume] timeJet T j u t := by
  have hi := uniqueDiffOn_Icc (show -T < T by linarith)
  rw [h.compatible_derivative hi m 2 j le_top ht,← h.timeJet_rep hT j 2 le_rfl ht]
  exact (Hs.realRepresentative_ae (by norm_num) _ _).symm

include h in
theorem timeJet_curve (j : ℕ) : Curve I ⊤ (timeJet T j u) := by
  have hi := uniqueDiffOn_Icc (show -T < T by linarith)
  refine ⟨fun t ht => ?_,fun m => ⟨iteratedDerivWithin j (h.atOrder m) I,?_,
    fun _ ht => h.timeJet_ae hT j m ht⟩⟩
  · rw [← h.timeJet_rep hT j 2 le_rfl ht]
    exact Hs.realRepresentative_continuous (by norm_num) _
  · induction j with
    | zero => rw [iteratedDerivWithin_zero]; exact h.regular m
    | succ j ih =>
      rw [iteratedDerivWithin_succ]
      exact (contDiffOn_infty_iff_derivWithin hi).mp ih |>.2

include h in
theorem jets_timeJet (j : ℕ) (α : MultiIndex 3) (ht : t ∈ I) (x : Domain) :
    jets α (timeJet T j u) t x = iteratedDerivWithin j (fun s => jets α u s x) I t := by
  let m := (∑ i,α i) + 2
  have hi := uniqueDiffOn_Icc (show -T < T by linarith)
  have he := h.evaluate_derivative hi α m le_rfl j le_top ht x
  rw [jetMap_apply,h.timeJet_rep hT j m (by unfold m; omega) ht] at he
  exact he

end Curve
end Curvature.Einstein.Iteration
