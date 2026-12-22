import Curvature.Exterior.GraphSlope
import Curvature.Exterior.GraphBounds
import Curvature.Exterior.GraphSmall

/-!
# Graph coordinates on the buffered ball

Lemma 70.9 (`st:fd094-1:graph-domain`). One threshold suffices for
all the slices and all the centres. It uses only the low constants
K, M, M₀ and M₁. Uniqueness is on the full open half ball, even
though the construction takes place in a smaller compact ball.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior

open Einstein (SpatialVector point)
open Sobolev (classicalGradient)

def graphCost (K M M₀ M₁ : ℝ) :=
  graphConstant (Velocity.constant K M M₀ M₁) M M₀

def graphLimit (K M M₀ M₁ : ℝ) :=
  min (Velocity.threshold K M M₀ M₁) (GraphSmall.threshold K (graphCost K M M₀ M₁) M₀)

theorem graphCost_pos {K M M₀ : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (h₀ : 0 < M₀) (M₁ : ℝ) :
    0 < graphCost K M M₀ M₁ :=
  graphConstant_pos (Velocity.constant_pos hK _ _ _) hM h₀

theorem graphLimit_mem {K M M₀ : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (h₀ : 0 < M₀) (M₁ : ℝ) :
    graphLimit K M M₀ M₁ ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min (Velocity.threshold_mem hK hM h₀ M₁).1
      (GraphSmall.threshold_pos hK (graphCost_pos hK hM h₀ M₁) h₀),
    (min_le_left _ _).trans (Velocity.threshold_mem hK hM h₀ M₁).2⟩

namespace Comparison

variable {p : Parameters} {η τ M B t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {Y : ℝ × SpatialVector → SpatialVector}
    (d : Comparison p η f j c τ M C)

theorem graph_height (hv : d.VelocityBounds B) (hi : GraphInverse (width f j) d.projection Y)
    (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ ball (0:SpatialVector) (3/8)) :
    |d.height Y t z - t| ≤ graphConstant B M (C 0) * f.enlarged η j := by
  have ha := d.input.amplitude_nonneg j
  have hb : 0 ≤ f.enlarged η j := add_nonneg ha (div_nonneg (sq_nonneg _) (radius_pos j).le)
  have hh : (f.amplitude j + η^2) * t ≤ 16 * f.enlarged η j :=
    GraphSmall.height ht ha d.input.small.1 d.input.time d.short
  have hm : 16*B ≤ graphConstant B M (C 0) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (d.costs 0).le (zero_le_one.trans d.size))) (by norm_num)
  calc
    _ ≤ B * (f.amplitude j + η^2) * t := hv.height t ht (Y (t,z)) (hi.smooth.maps ⟨ht,hz⟩)
    _ = B * ((f.amplitude j + η^2) * t) := mul_assoc _ _ _
    _ ≤ B * (16 * f.enlarged η j) := mul_le_mul_of_nonneg_left hh hv.positive.le
    _ = 16 * B * f.enlarged η j := by rw [← mul_assoc,mul_comm B]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hb

theorem graph_domain (hshort : M * width f j < 1/32)
    (hη : η ≤ graphLimit p.K M (C 0) (C 1)) :
    ∃ Y, Buffered d (graphCost p.K M (C 0) (C 1)) Y := by
  have h := le_min_iff.mp hη
  have hv := d.velocity_bounds h.1
  obtain ⟨Y,hi⟩ := d.graph_inverse hshort
  have hp := graphCost_pos p.size d.size (d.costs 0) (C 1)
  have he := d.input.small.1
  have ha := d.input.amplitude_nonneg j
  have hsmall := fun {q : ℝ} (hq : 0 ≤ q) =>
    GraphSmall.bounds p.size hp (d.costs 0) he h.2 ha (d.input.amplitude_le j) hq
  have ha' := hsmall (le_refl 0) (mul_nonneg hp.le (add_nonneg he ha))
  have hs := fun t (ht : t ∈ Icc 0 (width f j)) z (hz : z ∈ ball (0:SpatialVector) (3/8)) =>
    (hsmall (norm_nonneg _) (d.graph_slope hv hi ht hz)).2.2
  have hg := fun t (ht : t ∈ Icc 0 (width f j)) z (hz : z ∈ ball (0:SpatialVector) (3/8)) =>
    d.graph_bounds hi ht hz (hs t ht z hz).1 (hs t ht z hz).2
  exact ⟨Y,hp,hshort,ha'.1,ha'.2.1,hi,
    fun _ ht _ hz => d.graph_unit hi ht hz,
    fun _ ht _ hz => (d.graph_future hv hi ht hz).trans_lt (by norm_num),
    fun _ ht _ hz => d.graph_orthogonal hi ht hz,
    fun _ ht _ hz => d.graph_positive hi ht hz,
    fun _ ht _ hz => d.graph_maximal hi ht hz,
    fun _ ht _ hz => d.graph_height hv hi ht hz,
    fun t ht z hz => le_min (hs t ht z hz).1 (d.graph_slope hv hi ht hz),
    fun t ht z hz => (hg t ht z hz).1,fun t ht z hz => (hg t ht z hz).2⟩

end Comparison
end Curvature.Exterior
