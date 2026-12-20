import Curvature.Extension.Classical.Residual.Inverse
import Curvature.Extension.Classical.Products.Derivative

/-!
# Realizing algebraic expressions in the weak classes

Linear combinations, contractions and actual partial derivatives of
representatives agree almost everywhere with the corresponding
operations on the Sobolev classes. The constant Euclidean part of a
metric is handled separately when taking its first weak derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Weighted Mixed

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}
    {u v : Space L E ν} {f g : X → E}

def Realizes (u : Space L E ν) (f : X → E) : Prop := u.repr =ᵐ[volume] f

namespace Realizes

theorem ae (hu : Realizes u f) : u.repr =ᵐ[volume] f := hu

theorem congr (hu : Realizes u f) (he : ∀ x, f x = g x) : Realizes u g :=
  hu.ae.trans (Eventually.of_forall he)

theorem add (hu : Realizes u f) (hv : Realizes v g) :
    Realizes (u + v) (fun x => f x + g x) :=
  (on_volume (Space.repr_add _ _)).trans (hu.ae.add hv.ae)

theorem sub (hu : Realizes u f) (hv : Realizes v g) :
    Realizes (u - v) (fun x => f x - g x) :=
  (repr_sub _ _).trans (hu.ae.sub hv.ae)

theorem smul (hu : Realizes u f) (r : ℝ) :
    Realizes (r • u) (fun x => r • f x) :=
  (on_volume (Space.repr_smul r _)).trans (hu.ae.fun_comp (r • ·))

theorem sum {κ : Type*} [Fintype κ] {w : κ → Space L E ν}
    {a : κ → X → E} (hw : ∀ i, Realizes (w i) (a i)) :
    Realizes (∑ i, w i) (fun x => ∑ i, a i x) :=
  repr_sum w a hw

theorem unique (hu : Realizes u f) (hv : Realizes v f) : u = v :=
  Space.ext (on_top (hu.ae.trans hv.ae.symm))

end Realizes
end

section

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {f : X → E} {g : X → F}

theorem realizes_A (u : A E) : Realizes u u.representative := u.representative_ae.symm

namespace Realizes

theorem map_T {u : T E} (hu : Realizes u f) (B : E →L[ℝ] F) :
    Realizes (mapT B u) (fun x => B (f x)) :=
  (mapT_rep B u).trans (hu.ae.fun_comp B)

theorem map_Z {u : Z E} (hu : Realizes u f) (B : E →L[ℝ] F) :
    Realizes (mapZ B u) (fun x => B (f x)) :=
  (mapZ_rep B u).trans (hu.ae.fun_comp B)

theorem prodAT {u : A E} {v : T F} (hu : Realizes u f) (hv : Realizes v g)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Realizes (mulAT B u v) (fun x => B (f x) (g x)) := by
  refine (mulAT_repr B u v).trans ?_
  filter_upwards [hu.ae, hv.ae] with x hx hx'
  rw [hx, hx']

theorem prodTT {u : T E} {v : T F} (hu : Realizes u f) (hv : Realizes v g)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Realizes (mulTT B u v) (fun x => B (f x) (g x)) := by
  refine (mulTT_repr B u v).trans ?_
  filter_upwards [hu.ae, hv.ae] with x hx hx'
  rw [hx, hx']

theorem prodAZ {u : A E} {v : Z F} (hu : Realizes u f) (hv : Realizes v g)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Realizes (mulAZ B u v) (fun x => B (f x) (g x)) := by
  refine (mulAZ_repr B u v).trans ?_
  filter_upwards [hu.ae, hv.ae] with x hx hx'
  rw [hx, hx']

end Realizes
end

private theorem partial_of_weak (i : Spatial) {f g : X → ℝ}
    (h : Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] f g) :
    HasPartial i f ∧ g =ᵐ[volume] weakD i f := by
  have hw : Sobolev.HasWeakPartial ⊤ (unitIndex i) f g := by
    rwa [Sobolev.HasWeakPartial, coordinateDirections_unit]
  exact ⟨derivative_spec hw, (on_volume (derivative_unique hw)).symm⟩

theorem Realizes.derivative_T {u : T ℝ} {f : X → ℝ} (hu : Realizes u f) (i : Spatial) :
    HasPartial i f ∧ Realizes (dT ℝ i u) (weakD i f) :=
  partial_of_weak i ((dT_weak i u).congr (on_top hu.ae) EventuallyEq.rfl)

theorem Realizes.derivative_A {u : A ℝ} {f : X → ℝ} (hu : Realizes u f) (c : ℝ) (i : Spatial) :
    HasPartial i (fun x => c + f x) ∧ Realizes (dA ℝ i u) (weakD i (fun x => c + f x)) := by
  have he : Sobolev.HasWeakDeriv volume ⊤ [Sobolev.axis i] (fun _ : X => c) (fun _ => 0) := by
    simpa using Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume)
      (contDiffOn_const (c := c)) (Sobolev.axis i)
  apply partial_of_weak i
  simpa only [zero_add] using he.add ((dA_weak i u).congr (on_top hu.ae) EventuallyEq.rfl)

end Curvature.Extension.Classical.Residual
