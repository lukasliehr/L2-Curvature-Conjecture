import Curvature.Parabolic.Composition.Derivative.Point

/-!
# Smooth dependence on the parameter and the Sobolev jet

For `sc:parabolic:composition`, run the induction simultaneously over
the coefficient and its partials, on the same open set and with the
same exterior disk. The only continuity input is the order-zero result
for this family of substitutions.
-/

open Filter MeasureTheory Metric Set
open scoped Real Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Composition.Param

open Sobolev (Domain Hs)
open Sobolev.Product (H4)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {G : Domain d → X × Z → ℝ} {P : Set (Domain d)}
    {y₀ y₁ : X} {r : ℝ} (h : Param G P y₀ y₁ r)

def differential (z : Domain d × H4 Z) : (Domain d × H4 Z) →L[ℝ] H4 ℝ :=
  Derivative.field (fun i => (h.param i).value z) (fun j => (h.jet (.inr j)).value z)
    (fun j => der (.inr j) (G z.1) (y₁,0))

theorem differential_smooth {k : ℕ}
    (hi : ∀ F, ∀ e : Param F P y₀ y₁ r, ContDiffOn ℝ k e.value (P ×ˢ univ)) :
    ContDiffOn ℝ k h.differential (P ×ˢ univ) := by
  refine Derivative.smooth
    (a := fun z i => (h.param i).value z)
    (b := fun z j => (h.jet (.inr j)).value z)
    (c := fun z j => der (.inr j) (G z.1) (y₁,0))
    (fun i => hi _ (h.param i)) (fun j => hi _ (h.jet (.inr j))) ?_
  intro j
  exact (contDiffOn_infty.mp (h.jet (.inr j)).smooth k).comp
    (f := fun z : Domain d × H4 Z => (z.1,y₁,(0:Z)))
    (contDiffOn_fst.prodMk contDiffOn_const) (fun _ hz => ⟨hz.1,trivial⟩)

theorem induction
    (hc : ∀ F, ∀ e : Param F P y₀ y₁ r, ContinuousOn e.value (P ×ˢ univ)) :
    ContDiffOn ℝ ∞ h.value (P ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hc G h
  | succ k ih =>
    exact Derivative.successor (h.isOpen.prod isOpen_univ)
      (h.differential_smooth (k := k) (fun F e => ih e)) (fun z hz => h.point z hz.1)

theorem derivative
    (hc : ∀ F, ∀ e : Param F P y₀ y₁ r, ContinuousOn e.value (P ×ˢ univ))
    {z : Domain d × H4 Z} (hz : z.1 ∈ P) : HasFDerivAt h.value (h.differential z) z := by
  have hd := h.differential_smooth (k := 0) fun F e => by
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hc F e
  exact Derivative.hasFDerivAt (h.isOpen.prod isOpen_univ) hd.continuousOn
    (fun w hw => h.point w hw.1) ⟨hz,trivial⟩

end Curvature.Parabolic.Composition.Param
