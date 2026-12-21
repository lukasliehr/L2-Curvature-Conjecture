import Curvature.Einstein.ConeGauge.Expansion

/-!
# Gauge propagation on a cone up to a time face

In `st:a3-end-wave:cones` (1), expand the gauge wave in the open
interior. Equality on the whole relative domain follows from continuity
of the source, the first jet and the within-set second derivatives.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)

variable {D : Set X} {g : X → Sym 4} {x : X}

namespace ConeGauge

def principal (D : Set X) (g : X → Sym 4) (x : X) :=
  ∑ a, ∑ b, (g x).val⁻¹ a b • second D g x a b

theorem principal_smooth (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hd : MapsTo g D regular) : ContDiffOn ℝ ∞ (principal D g) D :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (inverse_entry hg hd a b).smul (second_smooth hu hg hd a b)

theorem identity_interior (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hd : MapsTo g D regular) (he : ∀ x ∈ D, reducedWithinAt D g x)
    (hx : x ∈ interior D) : principal D g x = source D g x (data D g x) := by
  have hr (y) (hy : y ∈ interior D) :=
    (reducedWithinAt_iff hg hd hy).mp (he y (interior_subset hy))
  have hw := (gauge_wave_regular isOpen_interior (hg.mono interior_subset)
    (hd.mono_left interior_subset) hr hx).2
  ext ν
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj ν
  rw [source_apply]
  have hp : principal D g x ν = ∑ a, ∑ b, (g x).val⁻¹ a b * second D g x a b ν := by
    change L (principal D g x) = _
    simp only [principal,map_sum,map_smul,smul_eq_mul]
    rfl
  have hv (j) : value j (data D g x) = C g j x := (CWithin_germ hx j).eq_of_nhds
  rw [hp]
  simp only [row,sub_apply,sum_apply,smul_apply,smul_eq_mul,ricciWithin_eq hg hd hx,hv]
  have hh := hw ν
  simp only [← remainder_apply hu hg hd hx,mul_sub,Finset.sum_sub_distrib] at hh
  exact eq_sub_iff_add_eq.mpr (by linarith only [hh])

theorem identity_on (hu : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D))
    (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (he : ∀ x ∈ D, reducedWithinAt D g x) :
    EqOn (principal D g) (fun x => source D g x (data D g x)) D :=
  Set.EqOn.of_subset_closure (fun _ hx => identity_interior hu hg hd he hx)
    (principal_smooth hu hg hd).continuousOn
    ((source_smooth hu hg hd).clm_apply (data_smooth hu hg hd)).continuousOn interior_subset hc

end ConeGauge

/-- A continuous source linear in the gauge value and its four first
derivatives. The coefficient field actually has all within derivatives. -/
theorem gauge_linear (hu : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D))
    (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular) (he : ∀ x ∈ D, reducedWithinAt D g x) :
    ∃ B : X → (X × (Fin 4 → X)) →L[ℝ] X, ContinuousOn B D ∧
      ∀ x ∈ D, (∑ i, ∑ j, (g x).val⁻¹ i j •
        fderivWithin ℝ (fun y => fderivWithin ℝ (gaugeColumn D g) D y (axis j)) D x (axis i)) =
        B x (gaugeColumn D g x,fun k => fderivWithin ℝ (gaugeColumn D g) D x (axis k)) :=
  ⟨ConeGauge.source D g,(ConeGauge.source_smooth hu hg hd).continuousOn,
    fun _ hx => ConeGauge.identity_on hu hc hg hd he hx⟩

end Curvature.Einstein
