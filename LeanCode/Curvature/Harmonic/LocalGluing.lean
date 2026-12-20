import Curvature.Harmonic.LocalGluing.Coordinates
import Curvature.Harmonic.Gluing

/-!
# Local inversion and distance error of the glued map

Lemma 17.58 (`st:fd019-3:local-gluing`). Use one coordinate radius and
one tail for the full pointed ball. Distances are finite on this ball
by the triangle inequality through its centre, including when the
ambient manifold is disconnected.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

/-- The supremum over all pairs in the same closed pointed ball. -/
def distanceError (n : ℕ) : ℝ :=
  let K := closedBall (hg (D.start+n)) (p (D.start+n)) 8
  ⨆ z : K × K, |((hg (D.start+n)).edist z.1 z.2).toReal -
    dist (D.glued n z.1) (D.glued n z.2)|

theorem finite_pair (n : ℕ) {q q' : M (D.start+n)}
    (hq : q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8)
    (hq' : q' ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8) :
    (hg (D.start+n)).edist q q' < ⊤ := by
  refine ((hg _).edist_triangle q (p _) q').trans_lt (ENNReal.add_lt_top.mpr ⟨?_,?_⟩)
  · rw [(hg _).edist_comm]
    exact hq.2.trans_lt ENNReal.ofReal_lt_top
  · exact hq'.2.trans_lt ENNReal.ofReal_lt_top

variable [∀ j, T2Space (M j)]

/-- Finiteness of the label set gives a simultaneous derivative bound
on every comparison patch. -/
theorem local_inverses :
    ∃ ι : ℝ, 0 < ι ∧ ∀ᶠ n in atTop, ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
      (mfderiv I I (D.glued n) q).IsInvertible ∧
        InjOn (D.glued n) ((hg (D.start+n)).spatialBall q ι) := by
  have hs := D.positive
  obtain ⟨κ,hκ,hκ'⟩ := exists_between
    (by positivity : 0 < min (s/4) (1 / (4 * Real.sqrt (Real.exp ε))))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hκ'
  refine ⟨κ / Real.sqrt (Real.exp ε),by positivity,?_⟩
  have hb (a) := (D.localMap_mixed a).derivative_bound
    (by positivity : 0 < 1 / (2 * Real.sqrt (Real.exp ε)))
  filter_upwards [D.representation_bound,eventually_all.mpr hb] with n hn hd q hq
  obtain ⟨a,w,hw,rfl⟩ := D.represent n hq
  exact D.inverse_near a n hκ h₁.le h₂.le hw (hn _ hq a w hw rfl).1 (hd a)

private theorem pair_close {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
      ∀ q' ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
        |((hg (D.start+n)).edist q q').toReal - dist (D.glued n q) (D.glued n q')| < δ := by
  have he (a b) := Metric.tendstoUniformlyOn_iff.mp (D.distances a b) (δ/3) (by positivity)
  have hv (a) := Metric.tendstoUniformlyOn_iff.mp (D.localMap_mixed a).uniform (δ/3) (by positivity)
  filter_upwards [D.representation_bound,eventually_all.mpr fun a => eventually_all.mpr (he a),
    eventually_all.mpr hv] with n hn hd hu q hq q' hq'
  obtain ⟨a,u,hu',rfl⟩ := D.represent n hq
  obtain ⟨b,v,hv',rfl⟩ := D.represent n hq'
  have ha := (hn _ hq a u hu' rfl).2
  have hb := (hn _ hq' b v hv' rfl).2
  have hpair := hd a b (u,v) ⟨D.patch_subset a ha,D.patch_subset b hb⟩
  have herr := (dist_dist_dist_le (D.h a u) (D.h b v)
    (D.localMap a n u) (D.localMap b n v)).trans_lt (add_lt_add (hu a u ha) (hu b v hb))
  rw [← Real.dist_eq]
  apply (dist_triangle _ (dist (D.h a u) (D.h b v)) _).trans_lt
  rw [dist_comm] at hpair
  exact (add_lt_add hpair herr).trans_le (by linarith)

/-- Bound the actual supremum on a tail, and each summand by that
supremum. This also supplies a bound for the real supremum construction. -/
theorem distanceError_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 ≤ D.distanceError n ∧ D.distanceError n ≤ δ ∧
      ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
      ∀ q' ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
        (hg (D.start+n)).edist q q' < ⊤ ∧
        |((hg (D.start+n)).edist q q').toReal - dist (D.glued n q) (D.glued n q')| ≤
          D.distanceError n := by
  filter_upwards [D.pair_close hδ] with n hn
  let K := closedBall (hg (D.start+n)) (p (D.start+n)) 8
  have hp : p (D.start+n) ∈ K := by
    letI := (hg (D.start+n)).emetric
    exact ⟨by norm_num, (show EDist.edist (p (D.start+n)) (p (D.start+n)) ≤ _ by simp)⟩
  let y : K := ⟨_,hp⟩
  letI : Nonempty K := ⟨y⟩
  let f (z : K × K) := |((hg (D.start+n)).edist z.1 z.2).toReal -
    dist (D.glued n z.1) (D.glued n z.2)|
  have h (z : K × K) : f z ≤ δ := (hn _ z.1.property _ z.2.property).le
  have hb : BddAbove (Set.range f) := ⟨δ,forall_mem_range.mpr h⟩
  exact ⟨(abs_nonneg _).trans (le_ciSup hb (y,y)),ciSup_le h,fun q hq q' hq' =>
    ⟨D.finite_pair n hq hq',le_ciSup hb (⟨q,hq⟩,⟨q',hq'⟩)⟩⟩

theorem distanceError_tendsto : Tendsto D.distanceError atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [D.distanceError_bounds (half_pos hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn.1]
  exact hn.2.1.trans_lt (half_lt_self hδ)

theorem local_gluing :
    ∃ ι : ℝ, 0 < ι ∧ Tendsto D.distanceError atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ D.distanceError n ∧
        (∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
          (mfderiv I I (D.glued n) q).IsInvertible ∧
            InjOn (D.glued n) ((hg (D.start+n)).spatialBall q ι)) ∧
        ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
        ∀ q' ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
          (hg (D.start+n)).edist q q' < ⊤ ∧
          |((hg (D.start+n)).edist q q').toReal - dist (D.glued n q) (D.glued n q')| ≤
            D.distanceError n := by
  obtain ⟨ι,hι,hi⟩ := D.local_inverses
  refine ⟨ι,hι,D.distanceError_tendsto,?_⟩
  filter_upwards [hi,D.distanceError_bounds zero_lt_one] with n hn he
  exact ⟨he.1,hn,he.2.2⟩

end Curvature.Harmonic.EuclideanData
