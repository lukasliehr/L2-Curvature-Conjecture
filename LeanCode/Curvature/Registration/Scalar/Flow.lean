import Curvature.Registration.Scalar.Flow.Bounds
import Curvature.Registration.Scalar.Flow.Germ
import Curvature.Registration.Scalar.Flow.Uniqueness

/-!
# Scalar registration on an open patch of product labels

The transport problem is solved jointly in the label and the clock.
The line equations use real-time derivatives on the closed interval.
The constructed solution has open smooth extensions locally, including
at either face. No compactness or connectedness of the patch is needed.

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

include h

theorem ambient_germs {Z : Domain → State} (hZ : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ D))
    (hd : ∀ x ∈ D, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun r => Z (r,x)) (rhs n Γ A B (t,x) (Z (t,x))) (Icc 0 T) t) :
    ∀ z ∈ Icc 0 T ×ˢ D, Coarea.ExtendsAt ∞ (Icc 0 T ×ˢ D) z Z := by
  rintro ⟨s,x⟩ hz
  obtain ⟨N,U,ho,hm,hN,he⟩ := h.n_germ _ hz
  obtain ⟨G,V,hv,hv',hG,hg⟩ := h.Γ_germ _ hz
  let W := (U ∩ V) ∩ N ⁻¹' Ioi 0
  have hW : IsOpen W := (hN.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (ho.inter hv) isOpen_Ioi
  have hw : (s,x) ∈ W := by
    refine ⟨⟨hm,hv'⟩,show 0 < N (s,x) from ?_⟩
    rw [he ⟨hz,hm⟩]
    exact h.positive _ hz
  apply solution_germ (G := field N G A B) h.isOpen hz.1 hz.2 hZ hW hw
  · exact field_smooth_on (U := W) (hN.mono (fun _ hw => hw.1.1))
      (hG.mono (fun _ hw => hw.1.2)) (fun _ hw => hw.2) h.A_smooth h.B_smooth
  · intro y hy r hr hwr
    have h₁ : N (r,y) = n (r,y) := he ⟨⟨hr,hy⟩,hwr.1.1⟩
    have h₂ : G (r,y) = Γ (r,y) := hg ⟨⟨hr,hy⟩,hwr.1.2⟩
    simpa only [field,rhs,velocity,h₁,h₂] using hd y hy r hr

theorem solve_terminal {u : X → State} (hu : ContDiffOn ℝ ∞ u D) :
    ∃ Z : Domain → State,
      (∀ z ∈ Icc 0 T ×ˢ D, Coarea.ExtendsAt ∞ (Icc 0 T ×ˢ D) z Z) ∧
      ∀ x ∈ D, Z (T,x) = u x ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun r => Z (r,x)) (rhs n Γ A B (t,x) (Z (t,x))) (Icc 0 T) t := by
  obtain ⟨Z,hZ,hd⟩ := Calculus.ClosedFlow.solve_terminal h.time h.isOpen h.field_smooth hu
    (h.continuation u)
  exact ⟨Z,h.ambient_germs hZ (fun x hx => (hd x hx).2),hd⟩

/-- Terminal data prescribe the spatial derivative and the normal velocity.
At this face the full differential of the resulting position is the
transported linear map. -/
theorem solve {Y₀ Y₁ : X → Target}
    (h₀ : ContDiffOn ℝ ∞ Y₀ D) (h₁ : ContDiffOn ℝ ∞ Y₁ D)
    (he : ∀ x ∈ D, A (Y₁ x) = Y₁ x) :
    ∃ Z : Domain → State,
      (∀ z ∈ Icc 0 T ×ˢ D, Coarea.ExtendsAt ∞ (Icc 0 T ×ˢ D) z Z) ∧
      ∀ x ∈ D, Z (T,x) = terminal n T Y₀ Y₁ x ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => Z (r,x))
          (rhs n Γ A B (t,x) (Z (t,x))) (Icc 0 T) t) ∧
        fderivWithin ℝ (fun z => (Z z).1) (Icc 0 T ×ˢ D) (T,x) = (Z (T,x)).2 := by
  obtain ⟨Z,hZ,hd⟩ := h.solve_terminal (h.terminal_smooth h₀ h₁)
  refine ⟨Z,hZ,fun x hx => ⟨(hd x hx).1,(hd x hx).2,?_⟩⟩
  exact h.terminal_differential (smooth_of_germs hZ) (fun y hy => (hd y hy).1) hx
    (he x hx) ((hd x hx).2 T (right_mem_Icc.mpr h.time.le))

theorem solution_unique {Z W : Domain → State} (he : ∀ x ∈ D, Z (T,x) = W (T,x))
    (hZ : ∀ x ∈ D, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun r => Z (r,x)) (rhs n Γ A B (t,x) (Z (t,x))) (Icc 0 T) t)
    (hW : ∀ x ∈ D, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun r => W (r,x)) (rhs n Γ A B (t,x) (W (t,x))) (Icc 0 T) t) :
    EqOn Z W (Icc 0 T ×ˢ D) := by
  rintro ⟨t,x⟩ hz
  exact h.unique hz.2 ordConnected_Icc Subset.rfl (hZ x hz.2) (hW x hz.2)
    (right_mem_Icc.mpr h.time.le) (he x hz.2) hz.1

end Coefficients

end Curvature.Registration.Scalar
