import Curvature.Optical.Bootstrap.Frame.Presentation

/-!
# The positive parallel frame of a transported graph

For Definition `depth:common-cap`. On every level of a branch the frame `γ(0)^{-1/2}∂_y` has one
parallel extension. It is orthonormal, its determinant in the graph basis is positive and it is
positively oriented with `(T,N)`. The equation is linear, so no bound on the optical fields enters.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (basis Basis₂)
open Heat.Plane (Comparable)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Tensor (transition)

variable {s : ℝ}

/-- The determinant of a parallel frame in the graph basis keeps its sign. -/
theorem positive_evolution {Λ : ℝ} {P : ℝ → Comparable Λ} {A : ℝ × X → X →L[ℝ] X}
    {e₀ : X → Basis₂} {e : ℝ → X → Basis₂} (E : ParallelFrame.Evolution s P A e₀ e)
    (h₀ : ∀ y, 0 < (transition (e₀ y) basis).det) {t : ℝ} (ht : t ∈ Icc 0 s) (y : X) :
    0 < (transition (e t y) basis).det := by
  let f (r : ℝ) := (transition (e r y) basis).det
  have hs : ContinuousOn f (Icc 0 s) := by
    have hc (i j) : ContinuousOn (fun r => transition (e r y) basis i j) (Icc 0 s) :=
      fun r hr => (E.matrix_entry hr y i j).continuousWithinAt
    simp only [f,Matrix.det_fin_two]
    exact ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))
  have hi : 0 < f 0 := by
    change 0 < (transition (e 0 y) basis).det
    rw [E.initial]
    exact h₀ y
  by_contra! h
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc' ht.1
    (hs.mono (Icc_subset_Icc_right ht.2)) (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨h,hi.le⟩)
  exact frame_det_ne (e r y) hr

variable {K₀ : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀) (z : ℝ)

/-- The level with its positive parallel frame, which is unique. -/
theorem Branch.exists_setting (ho : B.Oriented z) :
    ∃ H : Hodge.Setting s Space Space, H.toGeometry = B.geometry z ∧
      (∀ y, H.e 0 y = Root.frame (B.P₀ z) y) ∧
      ∀ H' : Hodge.Setting s Space Space, H'.toGeometry = B.geometry z →
        (∀ y, H'.e 0 y = Root.frame (B.P₀ z) y) →
          ∀ t ∈ Icc 0 s, ∀ y i, H'.e t y i = H.e t y i := by
  have hz : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr B.time.1.le
  have hc : ((B.chart z).P 0).g = (B.P₀ z).g := funext ((B.chart z).P_g hz)
  obtain ⟨e,E⟩ := (B.transport z).plane_evolution (Q := (B.chart z).P)
    (fun q hq => (B.chart z).P_g hq.1 q.2) (Root.smooth (B.P₀ z)) fun y i j => by
      rw [hc]
      exact Root.ortho _ y i j
  have hm {q : ℝ × X} (hq : q ∈ ParallelFrame.strip s) (i j : Fin 2) :
      (B.transport z).γ q (e q.1 q.2 i) (e q.1 q.2 j) = if i = j then 1 else 0 := by
    have h := E.ortho q.1 hq.1 q.2 i j
    rwa [(B.chart z).P_g hq.1 q.2] at h
  have hi (y : X) : ParallelFrame.signed (B.transport z) B.o e (0,y) = 1 := by
    rw [ParallelFrame.signed_eq (B.transport z) B.o e ⟨hz,mem_univ _⟩,E.initial]
    exact ho y
  let H : Hodge.Setting s Space Space :=
    { toGeometry := B.geometry z
      e := e
      parallel := ⟨E.smooth,fun t ht y => hm (q := (t,y)) ⟨ht,mem_univ _⟩,E.derivative⟩
      positive := fun _ ht y => positive_evolution E (Root.determinant (B.P₀ z)) ht y
      oriented := fun q hq => by
        have h := ParallelFrame.oriented (B.transport z) B.o (fun i => (E.smooth i).continuousOn)
          (fun _ hq => hm hq) hi q hq
        rw [ParallelFrame.signed_eq (B.transport z) B.o e hq] at h
        exact h }
  refine ⟨H,rfl,E.initial,fun H' hg h₀ t ht y i => ?_⟩
  have hA : ContinuousOn (fun r => -(B.transport z).A (r,y)) (Icc 0 s) :=
    (ParameterODE.time_continuous E.connection.continuousOn (mem_univ y)).neg
  have hd (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivWithinAt (fun r => H'.e r y i)
      (-((B.transport z).A (r,y) (H'.e r y i))) (Icc 0 s) r := by
    have h := H'.parallel.derivative r hr y i
    rwa [hg] at h
  exact (ParameterODE.solve_unique B.time.1.le hA (u := fun r => H'.e r y i) rfl hd ht).trans
    (ParameterODE.solve_unique B.time.1.le hA (u := fun r => e r y i)
      ((congrArg (fun b => b i) (E.initial y)).trans (congrArg (fun b => b i) (h₀ y)).symm)
      (fun r hr => E.derivative r hr y i) ht).symm

end Curvature.Optical.Bootstrap
