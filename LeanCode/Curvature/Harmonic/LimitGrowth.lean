import Curvature.Harmonic.Realization.Basic
import Curvature.Harmonic.Flat.Basic
import Curvature.Harmonic.TensorComparison

/-!
# Separated limit centres with cubic growth

Condition (3) of `st:fd019-2:identify`. Choose a separated subfamily of
the finite level in the limit metric. The uniform pair errors turn the
corresponding prelimit centres into a cover by balls of radius four
times the mesh. The bound for each of their volumes is independent of
the level and of the manifold index.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Harmonic

universe u v w
local notation "I" => 𝓘(ℝ, X)

section Finite

variable {ι Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {δ : ℝ}

/-- Select labels, retaining at most one label for each limit point. -/
private theorem separated_net (u : ι → Y) (s : Finset ι) (hδ : 0 < δ) :
    ∃ t : Finset ι, t ⊆ s ∧
      (t : Set ι).Pairwise (fun i j => δ ≤ dist (u i) (u j)) ∧
      ∀ i ∈ s, ∃ j ∈ t, dist (u i) (u j) < δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨t, ht, hsep, hnet⟩ := ih
    by_cases h : ∃ j ∈ t, dist (u a) (u j) < δ
    · refine ⟨t, ht.trans (Finset.subset_insert _ _), hsep, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h
      · exact hnet i hi
    push Not at h
    refine ⟨insert a t, Finset.insert_subset_insert _ ht, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact hsep.insert fun b hb _ => ⟨h b hb, by rw [dist_comm]; exact h b hb⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨_, Finset.mem_insert_self _ _, by rwa [dist_self]⟩
      obtain ⟨j, hj, hj'⟩ := hnet i hi
      exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩

private theorem finite_growth [Fintype ι] [MeasurableSpace Z] (μ : Measure Z)
    (u : ι → Y) (q : ι → Z) (o : ι) {C r v : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1/4) (hC : 0 < C)
    (herr : ∀ a b, |dist (q a) (q b) - dist (u a) (u b)| < δ)
    (hcover : ∀ z ∈ ball (q o) r, ∃ a, dist z (q a) < δ)
    (hlower : ENNReal.ofReal (v * r^3) ≤ μ (ball (q o) r))
    (hupper : ∀ a, μ (ball (q a) (4*δ)) ≤ ENNReal.ofReal C) :
    ∃ s : Finset Y, (s : Set Y) ⊆ ball (u o) (r+1) ∧
      (v / C) * r^3 ≤ (s.card : ℝ) ∧ (s : Set Y).Pairwise (fun x y => δ ≤ dist x y) := by
  classical
  let eligible := Finset.univ.filter fun a => u a ∈ ball (u o) (r+1)
  obtain ⟨t, ht, hsep, hnet⟩ := separated_net u eligible hδ
  have hsub : ball (q o) r ⊆ ⋃ b ∈ t, ball (q b) (4*δ) := by
    intro z hz
    obtain ⟨a, ha⟩ := hcover z hz
    have hmem : a ∈ eligible := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mem_ball] at hz ⊢
      linarith [(abs_lt.mp (herr a o)).1, dist_triangle (q a) z (q o), dist_comm (q a) z]
    obtain ⟨b, hb, hab⟩ := hnet a hmem
    refine mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, ?_⟩⟩
    rw [mem_ball]
    linarith [(abs_lt.mp (herr a b)).2, dist_triangle z (q a) (q b)]
  have hcard : ENNReal.ofReal (v * r^3) ≤ ENNReal.ofReal ((t.card : ℝ) * C) := by
    refine (hlower.trans (measure_mono hsub)).trans ?_
    apply (measure_biUnion_finset_le t _).trans
    simpa only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using Finset.sum_le_sum (s := t) (fun a _ => hupper a)
  have hinj : InjOn u (t : Set ι) := by
    intro i hi j hj he
    by_contra hne
    exact hδ.not_ge (by simpa [he] using hsep hi hj hne)
  refine ⟨t.image u, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (ht ha)).2
  · rw [Finset.card_image_of_injOn hinj, div_mul_eq_mul_div, div_le_iff₀ hC]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcard
  · rw [Finset.coe_image]
    exact hsep.image

end Finite

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)] [∀ j, SecondCountableTopology (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}

/-- Upper volume bound for one ball of radius four times the mesh. -/
def meshVolume (r₀ ε : ℝ) : ℝ :=
  (Real.exp ε) ^ (3/2:ℝ) * ((4 * mesh r₀ ε * √(Real.exp ε))^3 * (π * 4 / 3))

theorem meshVolume_pos (hr : 0 < r₀) (ε : ℝ) : 0 < meshVolume r₀ ε := by
  have := mesh_pos hr ε
  unfold meshVolume
  positivity

theorem Samples.volume_mesh (S : Samples hg p r₀ ε A) (a : A) (j : ℕ)
    (h : S.labels.start a ≤ j) :
    volumeMeasure (hg j) ((hg j).spatialBall (S.point a j h) (4 * mesh r₀ ε)) ≤
      ENNReal.ofReal (meshVolume r₀ ε) := by
  let χ := S.chart a j h
  let σ := 4 * mesh r₀ ε * √(Real.exp ε)
  have hσ : 0 < σ := by
    have := mesh_pos S.positive ε
    unfold σ
    positivity
  have hhalf : σ ≤ (r₀/10) / 2 := by
    have hb : mesh r₀ ε ≤ (r₀/10) / (8 * √(Real.exp ε)) := min_le_right _ _
    unfold σ
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * √(Real.exp ε))).mp hb]
  have hσ' : σ ≤ 4 * (r₀/10) := by linarith [S.positive]
  have hsub : ball 0 σ ⊆ χ.target := (ball_subset_ball hσ').trans (S.buffer a j h)
  have hbuf := S.margin a j h (mem_ball_self (hσ.trans_le hσ'))
    (show σ ≤ 4 * (r₀/10) - ‖(0:X)‖ by simpa using hσ')
  rw [S.symm_zero, show σ / √(Real.exp ε) = 4 * mesh r₀ ε from
    mul_div_cancel_right₀ _ (by positivity)] at hbuf
  apply (measure_mono hbuf).trans
  have hs : χ.symm '' ball 0 σ ⊆ χ.source :=
    image_subset_iff.mpr fun y hy => χ.map_target (hsub hy)
  have hm := (χ.isOpen_image_symm_of_subset_target isOpen_ball hsub).measurableSet
  have hh := S.harmonic a j h
  rw [volume_chart_sqrt_det (hg j) hh.atlas hm hs,
    show S.chart a j h '' (χ.symm '' ball 0 σ) = ball 0 σ from
      χ.image_symm_image_of_subset_target hsub]
  have hd (y : X) (hy : y ∈ ball 0 σ) :=
    determinant_comparison (hg j) hh.atlas (Real.one_le_exp S.tolerance.1.le)
      hh.exp_comparison (hsub hy)
  apply (setLIntegral_mono' measurableSet_ball
    (fun y hy => ENNReal.ofReal_le_ofReal (hd y hy).2)).trans
  rw [setLIntegral_const, EuclideanSpace.volume_ball_fin_three, meshVolume,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.exp ε)^(3/2:ℝ)),
    ENNReal.ofReal_mul (pow_nonneg hσ.le 3), ENNReal.ofReal_pow hσ.le]

namespace Realization

variable {S : Samples hg p r₀ ε A} {Y : Type w} [MetricSpace Y] (R : Realization S Y)

/-- The same positive separation and cubic coefficient work for all
positive integers n, even though the prelimit index may depend on n. -/
theorem growth {v : ℝ} (hv : 0 < v)
    (hvol : ∀ n : ℕ, 0 < n → ∀ᶠ j in atTop,
      ENNReal.ofReal (v * (n:ℝ)^3) ≤ volumeMeasure (hg j) ((hg j).spatialBall (p j) n)) :
    Flat.Growth R.pX := by
  classical
  have hδ := mesh_pos S.positive ε
  have hC := meshVolume_pos S.positive ε
  refine ⟨mesh r₀ ε, v / meshVolume r₀ ε, hδ, div_pos hv hC, fun n hn => ?_⟩
  let L := S.labels.level (n+1)
  let o : L := ⟨S.labels.base, S.labels.nested (Nat.zero_le _) S.labels.first⟩
  let u := fun a : L => R.F a.val 0
  have h₀ : (0 : X) ∈ ball 0 (2*(r₀/10)) := mem_ball_self (by linarith [S.positive])
  have herr : ∀ᶠ j in atTop, ∀ a b : L,
      dist (S.pair a.val b.val j (0,0)) (dist (u a) (u b)) < mesh r₀ ε :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      Metric.tendsto_nhds.mp (R.pair_tendsto a.val b.val h₀ h₀) _ hδ
  obtain ⟨j, hlow, hle, he⟩ := ((hvol n hn).and
    ((eventually_ge_atTop (S.labels.threshold (n+1))).and herr)).exists
  letI := (hg j).metric
  have hball (x : M j) (r : ℝ) : (hg j).spatialBall x r = ball x r := by
    rw [(hg j).spatialBall_connected]
    ext y
    change dist x y < r ↔ dist y x < r
    rw [dist_comm]
  let q := fun a : L => S.point a.val j ((S.labels.start_le a.property).trans hle)
  have hbase : q o = p j := S.base j _
  apply finite_growth (volumeMeasure (hg j)) u q o hδ (min_le_left _ _) hC
  · intro a b
    have hh := he a b
    rw [S.pair_eq ((S.labels.start_le a.property).trans hle)
      ((S.labels.start_le b.property).trans hle), S.symm_zero, S.symm_zero, Real.dist_eq] at hh
    exact hh
  · intro z hz
    rw [hbase] at hz
    have hz' : z ∈ (hg j).spatialBall (p j) (↑(n+1:ℕ)+1) := by
      rw [hball]
      exact ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨a, ha, had⟩ := S.cover (n+1) j hle z hz'
    rw [← (hg j).ofReal_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at had
    exact ⟨⟨a,ha⟩, had⟩
  · rw [hbase, ← hball]
    exact hlow
  · intro a
    rw [← hball]
    exact S.volume_mesh a.val j _

end Realization
end Curvature.Harmonic
