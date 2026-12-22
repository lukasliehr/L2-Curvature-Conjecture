import Curvature.Exterior.Velocity
import Curvature.Exterior.GraphGeometry

/-!
# Uniform slope of the graph over the projected ball

For `st:fd094-1:graph-domain`, each spatial component of the
normal is small by the velocity estimate. Orthogonality to the
graph tangents and the negative time pairing control the height
derivative. Summing the three squared partials gives the bound
for the full Cartesian gradient.
-/

open Filter Metric Set
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point metric)
open Sobolev (axis classicalGradient)

variable {p : Parameters} {η τ M B t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {Y : ℝ × SpatialVector → SpatialVector}

def graphConstant (B M M₀ : ℝ) := 16 * (B + M₀*M)

theorem graphConstant_pos (hb : 0 < B) (hm : 1 ≤ M) {M₀ : ℝ} (h : 0 < M₀) :
    0 < graphConstant B M M₀ := by unfold graphConstant; positivity

namespace Comparison

variable (d : Comparison p η f j c τ M C)
    (hv : d.VelocityBounds B) (hi : GraphInverse (width f j) d.projection Y)
    (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ ball (0:SpatialVector) (3/8))

include hv hi ht hz

theorem graph_future :
    metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) ≤ -1/4 := by
  rw [d.graph_eq hi ht hz]
  exact hv.orientation t ht _ (hi.smooth.maps ⟨ht,hz⟩)

theorem spatial_pair (i : Fin 3) :
    |metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis i.succ)| ≤
      2 * (B + C 0 * M) * (η + f.amplitude j) := by
  let u := d.graphNormal Y t z
  have ha := d.input.amplitude_nonneg j
  have he := d.input.small.1
  have hb := hv.positive
  have hm := d.size
  have hc := d.costs 0
  have hn : ‖u‖ ≤ M := d.bounded _ (d.graph_source hi ht hz)
  have hy : ‖u - axis 0‖ ≤ B * (η + f.amplitude j * t) :=
    hv.increment t ht _ (hi.smooth.maps ⟨ht,hz⟩)
  have hx := (PiLp.norm_apply_le (u - axis 0) i.succ).trans hy
  simp only [PiLp.sub_apply,axis,PiLp.single_apply,Fin.succ_ne_zero,ite_false,
    sub_zero,Real.norm_eq_abs] at hx
  have h := Velocity.form_error (d.metric_bound (d.graph_target hi ht hz)) u (axis i.succ)
  rw [Velocity.flat_axis,Sobolev.norm_axis,mul_one] at h
  change |RicciCoordinates.form (d.G (d.graph Y t z)).val u (axis i.succ)| ≤ _
  refine (le_trans (b := |_ - u i.succ| + |u i.succ|) ?_
    ((add_le_add (h.trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hc.le ha))) hx).trans ?_))
  · simpa only [sub_add_cancel] using abs_add_le (RicciCoordinates.form (d.G (d.graph Y t z)).val u (axis i.succ) - u i.succ) (u i.succ)
  have h₁ := mul_le_mul_of_nonneg_left (ht.2.trans d.short) (mul_nonneg hb.le ha)
  have h₂ := mul_nonneg (mul_nonneg hc.le (zero_le_one.trans hm)) he
  nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hc.le (zero_le_one.trans hm)) ha,mul_nonneg hb.le he]

theorem graph_slope :
    ‖classicalGradient (d.height Y t) z‖ ≤ graphConstant B M (C 0) * (η + f.amplitude j) := by
  let A := (B + C 0 * M) * (η + f.amplitude j)
  have ha : 0 ≤ A := mul_nonneg
    (add_nonneg hv.positive.le (mul_nonneg (d.costs _).le (zero_le_one.trans d.size)))
    (add_nonneg d.input.small.1 (d.input.amplitude_nonneg _))
  have hf := d.graph_future hv hi ht hz
  have hneg := hf.trans_lt (by norm_num : -(1:ℝ)/4 < 0)
  have h (i : Fin 3) : |classicalGradient (d.height Y t) z i| ≤ 8*A := by
    change |fderiv ℝ (d.height Y t) z (axis i)| ≤ _
    rw [d.height_axis hi ht hz hneg.ne,abs_div,abs_neg,abs_of_neg hneg]
    refine (div_le_iff₀ (neg_pos.mpr hneg)).mpr ((d.spatial_pair hv hi ht hz i).trans ?_)
    rw [mul_assoc (2:ℝ)]
    change 2*A ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hf ha]
  rw [graphConstant,mul_assoc]
  change _ ≤ 16*A
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (8*A)^2) fun i _ =>
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)).trans ?_
  simp
  nlinarith [sq_nonneg A]

end Comparison
end Curvature.Exterior
