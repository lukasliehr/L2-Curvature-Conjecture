import Curvature.Registration.Scalar.Flow.Terminal
import Curvature.Calculus.ClosedFlow.Terminal

/-!
# Uniqueness on closed subsegments of normal lines

The common point may be either endpoint or in the interior. For a
prescribed smooth position curve, only the linear-map equation is used.
The agreement statements remain true on a singleton segment.

See `sc:registration:scalar-existence`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

variable {T : ℝ} {D : Set X} {n : Domain → ℝ} {Γ : Domain → Domain →L[ℝ] Domain}
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (h : Coefficients T D n Γ A B)

namespace Coefficients

variable {x : X} {s a b : ℝ} {Y v : ℝ → Target} {L K : ℝ → Lin}

include h

theorem unique {I : Set ℝ} {z w : ℝ → State} (hx : x ∈ D)
    (hc : I.OrdConnected) (hi : I ⊆ Icc 0 T)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (rhs n Γ A B (t,x) (z t)) I t)
    (hw : ∀ t ∈ I, HasDerivWithinAt w (rhs n Γ A B (t,x) (w t)) I t)
    (hs : s ∈ I) (he : z s = w s) : EqOn z w I :=
  Calculus.ClosedFlow.unique h.time.le h.isOpen h.field_smooth hx hc hi hz hw hs he

theorem fixed_unique (hx : x ∈ D) (hi : Icc a b ⊆ Icc 0 T)
    (hY : ContDiffOn ℝ ∞ Y (Icc a b))
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt Y (v t) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, HasDerivWithinAt L ((L t).comp (Γ (t,x)) -
      (B (Y t) (v t)).comp (L t)) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, HasDerivWithinAt K ((K t).comp (Γ (t,x)) -
      (B (Y t) (v t)).comp (K t)) (Icc a b) t)
    (hs : s ∈ Icc a b) (he : L s = K s) : EqOn L K (Icc a b) := by
  rcases (hs.1.trans hs.2).eq_or_lt with rfl|hab
  · intro r hr
    rwa [show r = s from (le_antisymm hr.2 hr.1).trans (le_antisymm hs.2 hs.1).symm]
  have hu := uniqueDiffOn_Icc hab
  have hc : ContDiffOn ℝ ∞ v (Icc a b) :=
    (hY.derivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).congr
      (fun r hr => ((hv _ hr).derivWithin (hu _ hr)).symm)
  let U := Icc a b ×ˢ (univ : Set Lin) ×ˢ D
  let V := fun w : ℝ × Lin × X => w.2.1.comp (Γ (w.1,w.2.2)) -
    (B (Y w.1) (v w.1)).comp w.2.1
  have hΓ : ContDiffOn ℝ ∞ (fun w : ℝ × Lin × X => Γ (w.1,w.2.2)) U :=
    h.Γ_smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.comp contDiffOn_snd
      (mapsTo_univ _ _))) (fun _ hw => ⟨hi hw.1,hw.2.2⟩)
  have hc' : ContDiffOn ℝ ∞ (fun w : ℝ × Lin × X => w.2.1) U := by fun_prop
  have hπ : MapsTo (fun w : ℝ × Lin × X => w.1) U (Icc a b) := fun _ hw => hw.1
  have hB := (h.B_smooth.comp_contDiffOn (hY.comp contDiffOn_fst hπ)).clm_apply
    (hc.comp contDiffOn_fst hπ)
  have hV : ContDiffOn ℝ ∞ V U := (hc'.clm_comp hΓ).sub (hB.clm_comp hc')
  exact Calculus.ClosedFlow.unique hab.le h.isOpen hV hx ordConnected_Icc Subset.rfl
    hL hK hs he

theorem fixed_unique_vectors (hx : x ∈ D) (hi : Icc a b ⊆ Icc 0 T)
    (hY : ContDiffOn ℝ ∞ Y (Icc a b))
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt Y (v t) (Icc a b) t)
    (hL : DifferentiableOn ℝ L (Icc a b)) (hK : DifferentiableOn ℝ K (Icc a b))
    (hdL : ∀ t ∈ Icc a b, ∀ u, HasDerivWithinAt (fun r => L r u)
      (L t (Γ (t,x) u) - B (Y t) (v t) (L t u)) (Icc a b) t)
    (hdK : ∀ t ∈ Icc a b, ∀ u, HasDerivWithinAt (fun r => K r u)
      (K t (Γ (t,x) u) - B (Y t) (v t) (K t u)) (Icc a b) t)
    (hs : s ∈ Icc a b) (he : L s = K s) : EqOn L K (Icc a b) := by
  rcases (hs.1.trans hs.2).eq_or_lt with rfl|hab
  · intro r hr
    rwa [show r = s from (le_antisymm hr.2 hr.1).trans (le_antisymm hs.2 hs.1).symm]
  exact h.fixed_unique hx hi hY hv
    (fun r hr => from_vectors (uniqueDiffOn_Icc hab _ hr) (hL _ hr) (hdL r hr))
    (fun r hr => from_vectors (uniqueDiffOn_Icc hab _ hr) (hK _ hr) (hdK r hr)) hs he

end Coefficients
end Curvature.Registration.Scalar
