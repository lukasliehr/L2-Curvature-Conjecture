import Curvature.Graph.Envelopes.Basic
import Curvature.Optical.MassiveShear.AngularGradient
import Curvature.Optical.MassiveShear.Comparison.Regular
import Curvature.Optical.MassiveShear.Estimates.Realize

/-!
# The localized fields on their own faces

For Theorem `st:a19-shear-sector:comparison`. On the slab `|X| ≤ Cη` by the endpoint estimate, and
where the cutoff is not one the shear itself is at most `C_eη`. So `X° = ιX + (1-ι)χ̂` is of size
`η` at every point. The bounds of `X` and `χ̂` in `L²` on the cuts and `S ≤ 1` give its norm in `L²`
on the faces, and the sixth norm follows. The remainder satisfies `|Y°| ≤ |Y|`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt)
open AngularGeometry (two)
open Buffer (Step)
open Heat.Parameter (Time)
open PhaseSlab (chiHat)
open Sharp (X)

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
include H

/-- On every cut the size of `X` is at most the norm of the pair `(X,V)`. -/
theorem Split.inner_first_le (t : Time S) (y : X) :
    D.mag θ (fun p => U p θ) ((D.face v θ).Φ (t.val,y)) ≤ ‖D.components v θ U Z (t.val,y)‖ := by
  have h₁ := (H.component_sizes v θ t y).1
  have h₂ : D.at U t ((D.sheet v θ t).Φ y) θ = U ((D.sheet v θ t).Φ y) θ :=
    (H.at_value t ((D.sheet v θ t).κ y) θ).1
  rwa [h₂] at h₁

/-- The field `X` is of size `η` at every point of the slab. -/
theorem Split.first_size {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    D.phase.size p θ (U p θ) ≤ splitCost T prof * η := by
  obtain ⟨y,hy⟩ := D.exists_label hp θ
  have h₁ := (H.inner_first_le (D.phase.u (p.1,p.2,θ)) θ ⟨p.1,hp⟩ y).trans
    ((H.components_order (D.phase.u (p.1,p.2,θ)) θ ⟨p.1,hp⟩).2 y)
  rwa [hy] at h₁

/-- The field `X` is of size `η` in area `L²` on every cut. -/
theorem Split.first_leaf (t : Time S) : (D.face v θ).leaf 2 (D.mag θ fun p => U p θ) t.val ≤
    ENNReal.ofReal (2*splitCost T prof*η) := by
  have h₁ : (D.face v θ).leaf 2 (D.mag θ fun p => U p θ) t.val ≤
      eLpNorm (fun y => D.components v θ U Z (t.val,y)) 2 (D.cut v θ t).area :=
    eLpNorm_mono fun y => (Real.norm_of_nonneg (D.phase.size_nonneg _)).trans_le
      (H.inner_first_le v θ t y)
  have h₂ := (Sharp.Frame.leaf_two (D.plane v θ t).plane
    fun y => D.components v θ U Z (t.val,y)).1
  have h₃ : ENNReal.ofReal (√2) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left two_pos.le).mpr (by norm_num))
  refine h₁.trans (h₂.trans ((mul_le_mul' h₃ (H.components_order v θ t).1.two).trans_eq ?_))
  rw [← ENNReal.ofReal_mul two_pos.le,mul_assoc]

end Prepared

end Curvature.Optical.MassiveShear
