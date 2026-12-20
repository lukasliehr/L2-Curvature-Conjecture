import Curvature.Extension.Classical.Interior.Holder.Norm
import Curvature.Extension.Classical.Interior.Holder.Composition

/-!
# Interior Hölder estimates for the correction and its projection

The final regularity step of `st:classical-extension:annulus-higher`.
The shell neighbourhood and all constants are fixed before the field
and its size. The hypothesis on the metric is only its lower bound.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Matrix

namespace Curvature.Extension.Classical.Interior

open Holder

theorem interior_holder {α : ℝ} (hα : α ∈ Set.Ioo 0 (1/4:ℝ)) {H : Set X}
    (hh : shellA ⊆ interior H) (m : ℕ) (C : ℕ → ℝ) (hp : ∀ n, 0 ≤ C n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {v : X → CorrectionValue} {E : ℝ}, ContDiff ℝ ∞ v →
      E ∈ Set.Icc (0:ℝ) 1 → (∀ n, n ≤ m+3 → Controls H n v (C n*E)) →
      (∀ x ∈ H, ∀ w : X, (1/2:ℝ) * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (metricValue v x).mulVec w.ofLp) →
      holderNorm shellA m α (first v) + holderNorm shellA m α (projected v) ≤
        ENNReal.ofReal (B*E) := by
  obtain ⟨r,hr,hs⟩ := shellA_compact.exists_thickening_subset_open isOpen_interior hh
  let R := r/2
  have hR : 0 < R := half_pos hr
  have hH (x : X) (hx : x ∈ thickening R shellA) : ball x R ⊆ H := by
    have he := thickening_thickening_subset R R shellA
    rw [show R + R = r by unfold R; ring] at he
    exact (ball_subset_thickening hx R).trans (he.trans (hs.trans interior_subset))
  obtain ⟨D,hD,hd⟩ := exists_derivative_factor (H := H) m hR hp
  obtain ⟨L,hL,h₁⟩ := composition_bound (F := ⇑upper) m hD
    (fun _ _ ↦ upper.contDiff.contDiffAt) (map_zero upper)
  obtain ⟨P,hP,h₂⟩ := composition_bound (F := projectAt) m hD
    (fun _ hz ↦ projectAt_smooth hz) projectAt_zero
  have hn := normFactor_nonneg m R α
  refine ⟨normFactor m R α * (L+P), by positivity, ?_⟩
  intro v E hv hE hv' hpos
  have he := hE.1
  have hd' (x : X) (hx : x ∈ thickening R shellA) (i : ℕ) (hi : i ≤ m+1) :
      ‖iteratedFDeriv ℝ i v x‖ ≤ D * E := hd hv he hv' i hi x (hH x hx)
  have hz (x : X) (hx : x ∈ thickening R shellA) : v x ∈ ellipticValues D := by
    have ht := hd' x hx 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at ht
    refine ⟨mem_closedBall_zero_iff.mpr (ht.trans (mul_le_of_le_one_right
      (zero_le_one.trans hD) hE.2)), ?_⟩
    exact hpos x (hH x hx (mem_ball_self hR))
  have ha : α ≤ 1 := by linarith [hα.2]
  rw [first_eq, projected_eq]
  have hfirst := norm_bound (u := ⇑upper ∘ v) (m := m) hR (mul_nonneg hL he) ha
    (fun x _ ↦ upper.contDiff.contDiffAt.comp x hv.contDiffAt)
    (fun x hx ↦ h₁ hv.contDiffAt (hz x hx) hE (hd' x hx))
  have hsecond := norm_bound (u := projectAt ∘ v) (m := m) hR (mul_nonneg hP he) ha
    (fun x hx ↦ (projectAt_smooth (hz x hx)).comp x hv.contDiffAt)
    (fun x hx ↦ h₂ hv.contDiffAt (hz x hx) hE (hd' x hx))
  apply (add_le_add hfirst hsecond).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Extension.Classical.Interior
