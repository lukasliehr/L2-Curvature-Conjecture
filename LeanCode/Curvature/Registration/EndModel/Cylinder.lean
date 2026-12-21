import Curvature.Registration.EndModel.Reference

/-!
# The wave estimates on the translated cylinder

Step 4 of `st:fd217-1:registration`. The time axis fixes the orientation.
Both operator bounds, the spatial lower bound and the first derivative
bound use precisely the constants from the original wave.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Registration.EndModel

open Scalar (Target)
open Harmonic (X)
open Sobolev (axis)
open SmallGraph (cylinder entryLength)
open Einstein (point spacePart Sym Mat metric jet jetNorm)
open Einstein.EndWaves (Wave annulus)
open Weighted.TensorChange (Comparable)

variable {m : ℕ} {a B r R d s : ℝ} {D : MaximalData} {q : X}
    {c : Harmonic.ExteriorChart D.metric s (25/8)}
    {g : Target → Sym 4} {y : Target}
    (ha : 0 < a) (hr : s+2 < r) (h₁ : r+8 < ‖q‖) (h₂ : ‖q‖+8 < R)
    (hg : Wave m r R a d B c.G (c.J D.k) g)
    (hc : ∀ x ∈ Weighted.exterior s, Comparable (c.G x) 4⁻¹ 4)

include ha hg

theorem metric_on (q : X) : Chart.IsMetricOn (translate q g) (cylinder a 6) := by
  have hm := Einstein.isMetricOn (Einstein.Iteration.isOpen_openSlab _) hg.smooth hg.regular
  exact (hm.translate (point 0 q)).mono (SmallGraph.cylinder_open _ _)
    (fun _ hy => shifted_slab ha hy q)

theorem translated_bounds (q : X) (hy : y ∈ cylinder a 6) :
    ‖translate q g y‖ ≤ 8 ∧ ‖(translate q g y).inverse‖ ≤ 8 ∧
      entryLength (fderiv ℝ (translate q g) y) ≤ B ∧
      ‖translate q g y - translate q g (point 0 (spacePart y))‖ ≤ 1/100 := by
  have ht := shifted_slab ha hy q
  have hd := (hg.smooth.contDiffAt
    ((Einstein.Iteration.isOpen_openSlab _).mem_nhds ht)).differentiableAt (by simp)
  have he := hg.bounds (y 0) hy.1.le (spacePart y + q)
  dsimp only at he
  rw [← translated_shift,← translated_point] at he
  refine ⟨(form_bound _).trans he.1,(inverse_bound (hg.regular ht)).trans he.2.1,?_,?_⟩
  · unfold translate
    rw [fderiv_comp_add_right,entry_length hd]
    exact he.2.2.1
  · change ‖asForm (g (y + point 0 q)) - asForm (g (point 0 (spacePart y) + point 0 q))‖ ≤ _
    rw [← map_sub]
    exact (form_bound _).trans he.2.2.2

include hr h₁ h₂ hc

theorem translated_model : Cylinder a B (translate q g) := by
  have hm := metric_on ha hg q
  have hblock (x : X) (hx : ‖x‖ < 6) :
      (g (point 0 x + point 0 q)).val = Einstein.block (-1) 0 0 (c.G (x+q)) :=
    (initial hr h₁ h₂ hg hx).1
  refine ⟨ha,⟨fun _ hy => (translated_bounds ha hg q hy).1,
    fun _ hy => (translated_bounds ha hg q hy).2.2.2,?_,hm.symm,?_⟩,
    hm,?_,?_,fun _ hy => (translated_bounds ha hg q hy).2.1,
    fun _ hy => (translated_bounds ha hg q hy).2.2.1,?_⟩
  · intro y hy ht w
    have he : point 0 (spacePart y) = y := by rw [← ht,Einstein.point_spacePart]
    change RicciCoordinates.form (g (y+point 0 q)).val _ _ = _
    rw [← he,hblock _ hy.2,temporal_form]
  · intro y hy
    change RicciCoordinates.form (g (y+point 0 q)).val _ _ < _
    rw [form_dot]
    exact (hg.lorentz _ (shifted_slab ha hy q)).2.2.1.1
  · intro y hy w hw hn
    exact spatial_positive (hg.lorentz _ (shifted_slab ha hy q)).2.2.2 w hw hn
  · intro y hy
    unfold translate
    rw [Chart.ricci_translate,translated_shift]
    exact hg.vacuum _ hy.1 _ (shifted_annulus h₁ h₂ hy.2)
  · intro y hy ht w hw
    have he : point 0 (spacePart y) = y := by rw [← ht,Einstein.point_spacePart]
    have hw' : point 0 (spacePart w) = w := by rw [← hw,Einstein.point_spacePart]
    have hq : spacePart y + q ∈ Weighted.exterior s := by
      change s < _
      linarith [(shifted_annulus h₁ h₂ hy.2).1]
    have hl := (hc _ hq (spacePart w)).1
    change _ ≤ RicciCoordinates.form (g (y+point 0 q)).val w w
    rw [← he,hblock _ hy.2,← hw',norm_spatial,spatial_form]
    rw [div_eq_mul_inv,mul_comm]
    exact hl

end Curvature.Registration.EndModel
