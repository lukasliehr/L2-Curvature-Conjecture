import Curvature.Parabolic.Graph.CoefficientMap.Jet

/-!
# Smooth dependence on ambient parameters

The ambient partials in the jet are spatial derivatives of the
original joint function. The parameter space can have dimension zero.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (grad part)
open Sobolev (axis)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Ω : Set A} {g k : A → Field} {R : ℝ}

theorem fields_smooth (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Ω ×ˢ univ))
    (hk : ContDiffOn ℝ ∞ (Function.uncurry k) (Ω ×ˢ univ)) (i : Slot) :
    ContDiffOn ℝ ∞ (fun w : A × Ambient => fields (g w.1) (k w.1) i w.2)
      (Ω ×ˢ univ) := by
  rcases i with a|b
  · have hop := ho.prod (isOpen_univ (X := Ambient))
    have hh := (hg.fderiv_of_isOpen hop (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0:A),axis a)))
    refine hh.congr ?_
    rintro ⟨a₀,x⟩ hx
    have hd := (hg.contDiffAt (hop.mem_nhds hx)).differentiableAt (by simp)
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a₀ x)).fderiv (axis a)
  · fin_cases b
    · exact hg
    · exact hk

theorem J_family (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Ω ×ˢ univ))
    (hk : ContDiffOn ℝ ∞ (Function.uncurry k) (Ω ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun w : A × Source => J (g w.1) (k w.1) w.2) (Ω ×ˢ univ) := by
  have hc : ContDiffOn ℝ ∞ (fun w : A × Source => (w.1,position w.2)) (Ω ×ˢ univ) :=
    contDiffOn_fst.prodMk (position.contDiff.comp_contDiffOn contDiffOn_snd)
  have ht (i : Slot) := (fields_smooth ho hg hk i).comp hc
    (fun _ hw => ⟨hw.1,mem_univ _⟩)
  exact (WithLp.prodContinuousLinearEquiv 1 ℝ Matrices Plane).symm.contDiff.comp_contDiffOn
    (((contDiffOn_piLp 1).mpr fun i => (project 3).contDiff.comp_contDiffOn (ht i)).prodMk
      (direction.contDiff.comp_contDiffOn contDiffOn_snd))

theorem coefficients_family (ho : IsOpen Ω) (h : ∀ a ∈ Ω, Data R (g a) (k a))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Ω ×ˢ univ))
    (hk : ContDiffOn ℝ ∞ (Function.uncurry k) (Ω ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun w : A × Source => coeff (J (g w.1) (k w.1) w.2)) (Ω ×ˢ univ) :=
  coeff_smooth.comp (J_family ho hg hk) fun _ hw => J_mem (h _ hw.1) _

end Curvature.Parabolic.Graph.Coefficient
