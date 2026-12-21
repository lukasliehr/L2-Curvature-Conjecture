import Curvature.Einstein.LocalWave.Reduction.Gradient

/-!
# Four local harmonic functions from the symmetric reduction

The last step of `st:einstein-b:local-linear`. Transport ordinary
derivatives by the spacetime coordinate equivalence. The cutoff and
the exterior extension play no role on this inner cylinder.
-/

open Filter Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.LocalWave

open Sobolev (axis Domain)
open Frozen (State component)
open Wave (Eucl Point)

variable {T R : ℝ} {g : X → Sym 4} {U : Point 3 → Eucl 20}

private theorem derivative_transport {p : Point 3} (hu : DifferentiableAt ℝ U p)
    (a : Fin 4) (v : Point 3) (ha : spacetime v = axis a) :
    Dₐ a (U ∘ spacetime.symm) (spacetime p) = fderiv ℝ U p v := by
  have he : DifferentiableAt ℝ U (spacetime.symm (spacetime p)) := by
    rwa [spacetime.symm_apply_apply]
  rw [Dₐ, (he.hasFDerivAt.comp (spacetime p) spacetime.symm.toContinuousLinearMap.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ← ha, spacetime.symm_apply_apply]
  exact congrArg (⇑(fderiv ℝ U p)) (spacetime.symm_apply_apply v)

/-- On the open cylinder use the ordinary time and spatial partials of
the supplied smooth state. The velocity correction gives zero scalar wave. -/
theorem reduction (ht : 0 < T)
    (hu : ContDiffOn ℝ ∞ U (Ioo (-T) T ×ˢ ball 0 R))
    (h₀ : ∀ y ∈ ball 0 R, U (0,y) = initial y)
    (hp : ∀ p ∈ Ioo (-T) T ×ˢ ball 0 R, (spatial (g (spacetime p)).val⁻¹).PosDef)
    (he : ∀ p ∈ Ioo (-T) T ×ˢ ball 0 R,
      Frozen.A₀ 4 (g (spacetime p)).val (fderiv ℝ U p (1,0)) +
      (∑ j, Frozen.A 4 (g (spacetime p)).val j (fderiv ℝ U p (0,axis j))) +
      lower g (spacetime p) (U p) = 0) :
    ∃ Z : X → X, ContDiffOn ℝ ∞ Z (spacetime '' (Ioo (-T) T ×ˢ ball 0 R)) ∧
      (∀ x ∈ spacetime '' (Ioo (-T) T ×ˢ ball 0 R), ∀ μ,
        scalarWave g (fun y => Z y μ) x = 0) ∧
      ∀ y ∈ ball 0 R, Z (point 0 y) = point 0 y ∧
        fderiv ℝ Z (point 0 y) (axis 0) = axis 0 := by
  let V := U ∘ spacetime.symm
  have hs : ContDiffOn ℝ ∞ V (domain T R) := by
    refine hu.comp spacetime.symm.contDiff.contDiffOn ?_
    rintro _ ⟨p,hp,rfl⟩
    rwa [spacetime.symm_apply_apply]
  have hi (y : Domain 3) (hy : y ∈ ball 0 R) : V (point 0 y) = initial y := by
    change U (spacetime.symm (spacetime (0,y))) = _
    rw [spacetime.symm_apply_apply,h₀ _ hy]
  have hr (x : X) (hx : x ∈ domain T R) :
      Dₐ 0 (Z V) x = W V 0 x ∧
      (∀ j : Fin 3, Dₐ 0 (W V j.succ) x = Dₐ j.succ (W V 0) x) ∧
      Frozen.contraction (g x).val (fun a b => Dₐ a (W V b) x) = correction g x (V x) := by
    have hd := (hs.contDiffAt ((domain_open T R).mem_nhds hx)).differentiableAt (by simp)
    obtain ⟨p,hp',rfl⟩ := hx
    refine row_equations (z := g (spacetime p)) (hp p hp') hd
      ((corrected_iff _ _ _ _).mp ?_)
    have hd' := (hu.contDiffAt ((cylinder_open T R).mem_nhds hp')).differentiableAt (by simp)
    have hv : V (spacetime p) = U p := congrArg U (spacetime.symm_apply_apply p)
    rw [hv]
    unfold V
    simp only [derivative_transport hd' 0 _ spacetime_time,
      derivative_transport hd' _ _ (spacetime_space _)]
    exact he p hp'
  have hv := gradient_rows ht hs hi (fun x hx => (hr x hx).1) (fun x hx => (hr x hx).2.1)
  refine ⟨Z V,(component 0).contDiff.comp_contDiffOn hs,
    fun x hx => wave_of_rows (domain_open T R) hs hv g hx (hr x hx).2.2,?_⟩
  intro y hy
  have hx := mem_domain (show (0:ℝ) ∈ Ioo (-T) T from ⟨neg_neg_of_pos ht,ht⟩) hy
  constructor
  · rw [Z,hi _ hy,initial,Frozen.component_u]
  · change Dₐ 0 (Z V) (point 0 y) = _
    rw [hv _ hx,W,hi _ hy,initial]
    exact Frozen.component_v _ _ _

end Curvature.Einstein.LocalWave
