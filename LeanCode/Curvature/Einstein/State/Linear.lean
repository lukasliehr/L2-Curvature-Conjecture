import Curvature.Einstein.State.Time
import Curvature.Einstein.State.Frozen
import Curvature.Einstein.State.Gradient

/-!
# A single frozen solve in both time directions

Lemma 27.35 (`st:fd029-3:linear-step`). The force is formed before
changing time coordinates. A single compatible family of solutions
gives both the equation in every Sobolev order and the pointwise
equation. The range condition is used only for the new path.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

variable {T t : ℝ} {K L : Region} {G : Field E} {U V Y : Field State} {k : ℕ∞}

def AllOrders (u : Domain → State) : Prop :=
  ∀ m : ℕ, Weighted.MemSobolev ⊤ m u

theorem data_compatible {w : Wave.Data 3 40} {u : Domain → State}
    (hw : ∀ m, (Wave.physical m (w m) : Domain → State) =ᵐ[volume] u) :
    Wave.Compatible w := by
  intro m
  apply Hs.realPhysical_injective (Nat.cast_nonneg m)
  rw [Wave.physical_lower]
  exact Lp.ext ((hw (m+1)).trans (hw m).symm)

theorem AllOrders.data {u : Domain → State} (hu : AllOrders u) :
    ∃ w : Wave.Data 3 40, Wave.Compatible w ∧
      ∀ m, (Wave.physical m (w m) : Domain → State) =ᵐ[volume] u := by
  choose w hw _ using fun m => (hu m).exists_realSpace
  exact ⟨w,data_compatible hw,hw⟩

namespace SmoothPath
variable (h : SmoothPath K L T G V) {U₀ : Domain → State}

include h in
theorem force_curve : Curve (Icc (-T) T) ⊤ (force G V) :=
  (h.toStatePath.quadratic_curve h.smooth).clm_apply
    (((h.toStatePath.boundedJets h.smooth).reduced h.values).1)

include h in
theorem solution (h₀ : Continuous U₀) (hmem : AllOrders U₀) :
    ∃ Y : Field State, Curve (Icc (-T) T) ⊤ Y ∧ Y 0 = U₀ ∧ Solves T G V Y := by
  obtain ⟨u₀,hc,hi⟩ := hmem.data
  let f : Wave.Tower 3 40 := h.force_curve.atOrder
  have hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Icc (-T) T) := h.force_curve.regular
  have hfc (t) (ht : t ∈ Icc (-T) T) : Wave.Compatible (fun m => f m t) :=
    data_compatible (fun m => h.force_curve.represents m ht)
  obtain ⟨w⟩ := Wave.Centered.solve_all h.shift_full h.shift_short h.backward hc hf hfc
  refine ⟨Function.curry w.solution,⟨fun _ ht => (centered_slice w.joint ht).continuous,?_⟩,
    w.initial_value U₀ h₀ (hi 0).symm,h.solve_pointwise w
      (fun _ ht => (h.force_curve.represents 0 ht).symm)⟩
  intro m
  refine ⟨w.u m,w.smooth m,fun t ht => ?_⟩
  change (Wave.physical m (w.u m t) : Domain → State) =ᵐ[volume] _
  rw [(w.compatible t ht).physical_eq m]
  exact (w.represents t ht).symm

include h in
theorem linear_step (h₀ : Continuous U₀) (hmem : AllOrders U₀)
    (hi : ∀ x, ∀ j : Fin 3, fderiv ℝ (G 0) x (axis j) = Reduction.row j.succ (U₀ x)) :
    ∃ Y : Field State, ∃ hy : Curve (Icc (-T) T) ⊤ Y,
      Y 0 = U₀ ∧ Solves T G V Y ∧
      (∀ m t, t ∈ Icc (-T) T → HasDerivWithinAt (hy.atOrder m)
        ((h.toStatePath.rhs_curve h.smooth hy).atOrder m t) (Icc (-T) T) t) ∧
      (∀ t ∈ Icc (-T) T, ∀ x, DifferentiableAt ℝ (evolveMetric (G 0) Y t) x ∧
        ∀ j : Fin 3, fderiv ℝ (evolveMetric (G 0) Y t) x (axis j) =
          Reduction.row j.succ (Y t x)) ∧
      ((∀ t ∈ Icc (-T) T, ∀ x, decode (evolveMetric (G 0) Y t x) ∈ L.carrier) →
        SmoothPath K L T (evolveMetric (G 0) Y) Y) := by
  obtain ⟨W,hw,hw₀,he⟩ := h.solution h₀ hmem
  have hd : ∀ x, ∀ j : Fin 3, fderiv ℝ (G 0) x (axis j) = Reduction.row j.succ (W 0 x) :=
    by rwa [hw₀]
  exact ⟨W,hw,hw₀,he,fun m _ ht => hw.time_jet (h.toStatePath.rhs_curve h.smooth hw) he m ht,
    h.evolve_gradient hw he hd,h.evolve_path hw he hd⟩

end SmoothPath
end Curvature.Einstein.Iteration
