import Curvature.Harmonic.Samples
import Curvature.Harmonic.Distance
import Curvature.Harmonic.SelectSamples.Tree

/-!
# A common finite set of letters for all sampling trees

Lemma 17.40 (`st:fd019-2:select-samples`). In every chart the same
Euclidean balls suffice. Choose each child among points of the original
open length ball so that even centres near its boundary stay inside.
-/

open Filter Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Selection

local notation "I" => 𝓘(ℝ, X)

variable {r₀ ε R L : ℝ} {P : Finset X}

/-- The finite cover depends only on the two sampling parameters. -/
def Covers (r₀ ε : ℝ) (P : Finset X) : Prop :=
  ∀ y ∈ Metric.closedBall (0 : X) ((r₀/10)/2),
    ∃ a : P, dist y a.val < mesh r₀ ε / (3 * √(Real.exp ε))

theorem finite_cover (hr : 0 < r₀) (ε : ℝ) : ∃ P, Covers r₀ ε P := by
  have hδ := mesh_pos hr ε
  obtain ⟨s,_,hs,h⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:X) ((r₀/10)/2)).totallyBounded
    (mesh r₀ ε / (3 * √(Real.exp ε))) (by positivity)
  refine ⟨hs.toFinset,fun y hy => ?_⟩
  obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp (h hy)
  exact ⟨⟨a,hs.mem_toFinset.mpr ha⟩,mem_ball.mp ha'⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] {g : BilinearField I M} {hg : IsRiemannian I g} {p q : M}

/-- The extra radius r₀ in the threshold provides a compact closed
ball at every candidate centre, with room for its harmonic chart. -/
theorem chart_at (hr : 0 < r₀) (hε : ε ∈ Ioc (0:ℝ) (1/20)) (hR : 0 < R)
    (hL : R + r₀ ≤ L)
    (hk : ∀ ρ, 0 < ρ → ρ ≤ L → IsCompact (closedBall hg p ρ))
    (hh : ∀ q ∈ hg.spatialBall p L, ENNReal.ofReal r₀ ≤ radius hg ε q)
    (hq : q ∈ hg.spatialBall p R) :
    ∃ χ, IsHarmonicChart hg q (r₀/2) ε χ ∧ ball 0 (4 * (r₀/10)) ⊆ χ.target := by
  have hq' : hg.edist p q < ENNReal.ofReal R := hq
  have hm := hh q (hq'.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  rw [← mul_div_assoc]
  apply sample_chart hr hε hm
  refine (hk (R+r₀) (by positivity) hL).of_isClosed_subset
    (closedBall_closed hg q _) (fun z hz => ⟨by positivity,?_⟩)
  rw [ENNReal.ofReal_add hR.le hr.le]
  exact (hg.edist_triangle p q z).trans (add_le_add hq'.le
    (hz.2.trans (ENNReal.ofReal_le_ofReal (half_le_self hr.le))))

variable [PreconnectedSpace M]

private theorem near_chart {χ : OpenPartialHomeomorph M X}
    (hr : 0 < r₀) (hχ : IsHarmonicChart hg q (r₀/2) ε χ)
    (hc : Comparison g χ (Real.exp ε))
    {z : M} (hz : hg.dist q z < 2 * mesh r₀ ε) :
    z ∈ χ.source ∧ χ z ∈ ball 0 ((r₀/10)/2) := by
  have hs : z ∈ χ.source := by
    rw [hχ.source,hg.spatialBall_connected]
    change hg.dist q z < r₀ / 2
    linarith [mesh_small hr hχ.tolerance.1]
  have hi := (upper_inclusion hg hχ.atlas (Real.exp_pos ε) hc hχ.source hχ.centered hs).1
  have hb : mesh r₀ ε ≤ (r₀/10) / (8 * √(Real.exp ε)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hb
  refine ⟨hs,mem_ball_zero_iff.mpr (hi.trans_lt ?_)⟩
  change √(Real.exp ε) * hg.dist q z < _
  linarith [mul_lt_mul_of_pos_left hz (Real.sqrt_pos.mpr (Real.exp_pos ε))]

private theorem children (hr : 0 < r₀) (hP : Covers r₀ ε P)
    (q : hg.spatialBall p R) {χ : OpenPartialHomeomorph M X}
    (hχ : IsHarmonicChart hg q.val (r₀/2) ε χ)
    (hi : ball 0 (4 * (r₀/10)) ⊆ χ.target) :
    ∃ child : P → hg.spatialBall p R, ∀ z : hg.spatialBall p R,
      hg.dist q z < 2 * mesh r₀ ε → ∃ a, hg.dist z (child a) < mesh r₀ ε := by
  classical
  let b := mesh r₀ ε / (3 * √(Real.exp ε))
  let good (a : P) (y : hg.spatialBall p R) :=
    y.val ∈ χ.source ∧ χ y ∈ ball 0 ((r₀/10)/2) ∧ dist (χ y) a.val < b
  have selectChild (a : P) : ∃ y, (∃ z, good a z) → good a y := by
    by_cases h : ∃ z, good a z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨q,fun hz => (h hz).elim⟩
  choose child hchild using selectChild
  refine ⟨child,fun z hz => ?_⟩
  have hc : Comparison g χ (Real.exp ε) := fun y hy v => by
    simpa only [Real.exp_neg] using hχ.comparison y hy v
  obtain ⟨hz₁,hz₂⟩ := near_chart hr hχ hc hz
  obtain ⟨a,ha⟩ := hP _ (ball_subset_closedBall hz₂)
  obtain ⟨hy₁,hy₂,hy₃⟩ := hchild a ⟨z,hz₁,hz₂,ha⟩
  have hu : ball (0:X) ((r₀/10)/2) ⊆ ball 0 (4 * (r₀/10)) := ball_subset_ball (by linarith)
  have he := upper_distance hg hχ.atlas (Real.exp_pos ε) hc hi hz₁ hy₁ (hu hz₂) (hu hy₂)
  have hd : hg.dist z (child a) ≤ √(Real.exp ε) * ‖χ (child a) - χ z‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),hg.ofReal_dist]
    exact he
  refine ⟨a,hd.trans_lt ?_⟩
  have hx : ‖χ (child a) - χ z‖ < 2 * b := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle _ a.val _).trans_lt (add_lt_add hy₃ (by rwa [dist_comm]))
  apply (mul_lt_mul_of_pos_left hx (Real.sqrt_pos.mpr (Real.exp_pos ε))).trans
  unfold b
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith [mul_pos (mesh_pos hr ε) (Real.sqrt_pos.mpr (Real.exp_pos ε))]

/-- A fixed finite word space suffices for every manifold meeting the
radius hypotheses at level R. Only the final generation is needed. -/
theorem finite_net (hr : 0 < r₀) (hε : ε ∈ Ioc (0:ℝ) (1/20)) (hP : Covers r₀ ε P)
    (hR : 0 < R) (hL : R + r₀ ≤ L)
    (hk : ∀ ρ, 0 < ρ → ρ ≤ L → IsCompact (closedBall hg p ρ))
    (hh : ∀ q ∈ hg.spatialBall p L, ENNReal.ofReal r₀ ≤ radius hg ε q) :
    ∃ F : (Fin ⌈R / mesh r₀ ε⌉₊ → P) → hg.spatialBall p R,
      ∀ z ∈ hg.spatialBall p R, ∃ w, hg.edist z (F w) < ENNReal.ofReal (mesh r₀ ε) := by
  have hex (q : hg.spatialBall p R) :
      ∃ child : P → hg.spatialBall p R, ∀ z : hg.spatialBall p R,
        hg.dist q z < 2 * mesh r₀ ε → ∃ a, hg.dist z (child a) < mesh r₀ ε := by
    obtain ⟨χ,hχ,hi⟩ := chart_at hr hε hR hL hk hh q.property
    exact children hr hP q hχ hi
  letI : MetricSpace M := hg.metric
  have he : hg.spatialBall p R = ball p R := by
    rw [hg.spatialBall_connected]
    ext z
    change dist p z < R ↔ z ∈ ball p R
    exact mem_ball'.symm
  rw [he] at hex ⊢
  choose child hc using hex
  have hδ := mesh_pos hr ε
  let m := ⌈R / mesh r₀ ε⌉₊
  obtain ⟨F,hF⟩ := generation hg.approximate_segments hR hδ child hc m
  refine ⟨F,fun z hz => ?_⟩
  have hd : R ≤ (m : ℝ) * mesh r₀ ε := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hz' : dist p z < (m+1:ℝ) * mesh r₀ ε := by
    rw [add_mul,one_mul]
    exact (mem_ball'.mp hz).trans_le (hd.trans (le_add_of_nonneg_right hδ.le))
  obtain ⟨w,hw⟩ := hF ⟨z,hz⟩ hz'
  refine ⟨w,?_⟩
  rw [← hg.ofReal_dist,ENNReal.ofReal_lt_ofReal_iff hδ]
  exact hw

end Curvature.Harmonic.Selection
