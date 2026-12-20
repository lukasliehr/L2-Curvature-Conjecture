import Curvature.Optical.Initial.Joint

/-!
# Solutions near one reference trajectory

Lemma 29.13 (`st:fd031-1:initial-derivatives`). The spatial regularity
of `V` gives one neighbourhood of initial states for all times in the
compact interval. Extra joint regularity is only used in the final
interior conclusion.
-/

open Filter Set Function
open scoped ContDiff Topology
open Curvature.Parabolic Curvature.CurveIntegral

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ}

/-- **Lemma 29.13**. Both within-interval time derivative statements and
all spatial operator-norm continuity statements are fields of `InitialFamily`. -/
theorem initial_derivatives (hab : a < b) (t₀ : Icc a b) {V : ℝ × E → E} {U : Set (ℝ × E)}
    (hU : IsOpen U) {k : ℕ∞} (hV : SpatialRegular k U V) (hk : 1 ≤ k)
    {w₀ : ℝ → E} (hw : Solution U V (Icc a b) w₀) :
    ∃ (W : Set E) (z : ℝ × E → E), IsOpen W ∧ w₀ t₀ ∈ W ∧
      (∀ t ∈ Icc a b, z (t, w₀ t₀) = w₀ t) ∧ InitialFamily k U V t₀ W z := by
  obtain ⟨W, Z, B, ho, hw₀, he₀, h⟩ := initial_paths t₀ hU hV hk hw
  let z := PathFamily.realize hab.le Z
  have he (x : E) (t : Icc a b) : Z x t = z (t, x) := (PathFamily.realize_apply hab.le x t).symm
  have hs : SpatialRegular k (Icc a b ×ˢ W) z :=
    spatialRegular_of_paths hab.le ho h.state (fun x _ => he x)
  have hv : SpatialRegular k (Icc a b ×ˢ W) (fun p => V (p.1, z p)) :=
    spatialRegular_of_paths hab.le ho h.velocity (h.velocity_eval hab.le)
  have hsol : ∀ x ∈ W, Solution U V (Icc a b) (fun t => z (t, x)) :=
    fun _ hx => h.solution hab.le hx
  refine ⟨W, z, ho, hw₀, ?_, hsol, fun _ hx => h.initial hab.le hx,
    ⟨Z, h.state, fun x _ => he x⟩, hs, hv, h.time_jet hab.le ho,
    h.time_spatial hab.le ho hV hk, fun _ hx => h.initial_spatial hab.le ho hx,
    fun _ hℓ => joint_regularity ho hℓ hs hsol (h.time_jet hab.le ho)⟩
  intro t ht
  exact (he _ ⟨t, ht⟩).symm.trans (he₀ _)

end Curvature.Optical
