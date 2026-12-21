import Curvature.Registration.EndModel.Cylinder
import Curvature.Registration.EndModel.Label

/-!
# One comparison metric for both ends

Step 4 of `st:fd217-1:registration`. Any one of the waves on a
sufficiently large annulus gives the same comparison model for
the two reversed caps. The bounds on the cylinder are independent
of both the centre and the outer radius.
-/

open Filter Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Registration.EndModel

open Scalar (Target)
open Harmonic (X)
open Einstein.EndWaves (Wave)
open Weighted.TensorChange (Comparable)

open Einstein (point jet)
open Einstein.CanonicalData (g₀ g₁)

/-- Translation also preserves the full canonical prescription, including
the gauge components of the time derivative. -/
theorem canonical {m : ℕ} {a B r R d : ℝ} {q z : X}
    {g : Target → Einstein.Sym 4} {h l : Einstein.CanonicalData.Field}
    (h₁ : r+8 < ‖q‖) (h₂ : ‖q‖+8 < R) (hg : Wave m r R a d B h l g)
    (hz : ‖z‖ < 6) :
    let G := fun y => g (y + point 0 q)
    let H := fun x => h (x+q)
    let L := fun x => l (x+q)
    G (point 0 z) = g₀ H z ∧ jet G (point 0 z) 0 = g₁ H (-L) z := by
  intro G H L
  have he := shifted_annulus h₁ h₂ hz
  have hi := hg.initial (z+q) ⟨by linarith [he.1],by linarith [he.2]⟩
  have hj : jet G (point 0 z) 0 = jet g (point 0 (z+q)) 0 := by
    unfold G jet
    rw [fderiv_comp_add_right,translated_point]
  have hs : Einstein.CanonicalData.shift H z = Einstein.CanonicalData.shift h (z+q) := by
    have hd (i j k : Fin 3) : Einstein.CanonicalData.dh H z i j k =
        Einstein.CanonicalData.dh h (z+q) i j k := by
      unfold Einstein.CanonicalData.dh H
      rw [fderiv_comp_add_right (f := fun x => h x j k)]
    funext i
    simp only [Einstein.CanonicalData.shift,hd]
    rfl
  constructor
  · unfold G
    rw [translated_point]
    exact hi.1
  · rw [hj,hi.2,g₁,g₁,hs]
    rfl

theorem bridge (D : MaximalData) {m : ℕ} {a B r R d s : ℝ}
    (c : Harmonic.ExteriorChart D.metric s (25/8)) {x : D.M} {g : Target → Einstein.Sym 4}
    (ha : 0 < a) (hr : s+2 < r) (hc : ∀ y ∈ Weighted.exterior s, Comparable (c.G y) 4⁻¹ 4)
    (hx : x ∉ Green.endCap c.y (r+8)) (hR : ‖c.y x‖+8 < R)
    (hg : Wave m r R a d B c.G (c.J D.k) g) :
    ∃ χ : OpenPartialHomeomorph D.M X, Match D x a B (translate (c.y x) g) χ := by
  have ht : x ∈ Green.endTail c.y (r+8) := not_not.mp hx
  have hq : r+8 < ‖c.y x‖ := ht.2
  have h := translated_model ha hr hq hR hg hc
  refine ⟨label c.y (c.y x),match_of_base h c.chart ht.1 ?_ (base ha hr hq hR hg)⟩
  intro z hz
  have he := shifted_annulus hq hR ((mem_ball_zero_iff.mp hz).trans (by norm_num : (5:ℝ) < 6))
  exact c.mem_target.mpr (by linarith [he.1])

end Curvature.Registration.EndModel
