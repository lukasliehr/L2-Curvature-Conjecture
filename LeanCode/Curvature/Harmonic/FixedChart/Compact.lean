import Curvature.Harmonic.InteriorHessian.Matrix
import Curvature.Harmonic.Endpoint
import Curvature.Harmonic.LimitBackground
import Curvature.Harmonic.Diagonal

/-!
# One uniformly convergent subsequence on every interior ball

The first step of `sc:harmonic:strong-fixed-chart`. Use the endpoint
estimate on an intermediate open ball and extract on a closed ball
strictly inside it. Rational radii supply the countable family.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region)
open RicciCoordinates (Mat)

variable {c : Domain 3} {r s R ρ : ℝ} {w : Domain 3 → Mat 3}
    {g : ℕ → Domain 3 → Mat 3}

/-- Pointwise bounds on the given continuous representative. -/
private theorem endpoint_bounds (hs : 0 < s) (hsR : s < R)
    (hw : ContinuousOn w (ball c s))
    (h : OrderedData (region c R) 2 2 w (D₁ w) (D₂ w))
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hb : orderedSize (region c R) 2 2 w (D₁ w) (D₂ w) ≤ C)
    {x y : Domain 3} (hx : x ∈ ball c s) (hy : y ∈ ball c s) :
    let M := (ENNReal.ofReal (endpointConstant R) * C).toReal
    ‖w x‖ ≤ M ∧ dist (w x) (w y) ≤ M * Real.sqrt (dist x y) := by
  letI := InteriorHessian.frobeniusInner 3
  obtain ⟨v, -, -, hu, -, he⟩ := endpoint hs hsR h
  have hv := hu w hw EventuallyEq.rfl
  let L := ENNReal.ofReal (endpointConstant R) * C
  have hL : L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne
  have h₀ : Morrey.supSize (ball c s) v ≤ L :=
    (le_add_right (le_add_right le_rfl)).trans (he.trans (mul_le_mul_right hb _))
  have h₁ : Morrey.seminorm (ball c s) (1/2) v ≤ L :=
    (le_add_left le_rfl).trans (he.trans (mul_le_mul_right hb _))
  dsimp only
  rw [hv hx, hv hy]
  constructor
  · have hm : ‖v x‖ₑ ≤ L := (le_iSup₂_of_le x hx le_rfl).trans h₀
    simpa only [toReal_enorm] using ENNReal.toReal_mono hL hm
  · by_cases hxy : x = y
    · simp [hxy]
    have hm : ‖v x - v y‖ₑ / ENNReal.ofReal (‖x-y‖ ^ (1/2:ℝ)) ≤ L :=
      (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup
        (fun _ : x ≠ y => ‖v x - v y‖ₑ / ENNReal.ofReal (‖x-y‖ ^ (1/2:ℝ))) hxy))).trans h₁
    have hp := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) (1/2)
    have ht := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp hm
    simpa only [L, dist_eq_norm, Real.sqrt_eq_rpow, toReal_enorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top) ht

private theorem extract (hr : 0 < r) (hrR : r < R)
    (hs : ∀ n, ContinuousOn (g n) (ball c R))
    (hd : ∀ n, OrderedData (region c R) 2 2 (g n) (D₁ (g n)) (D₂ (g n)))
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hb : ∀ n, orderedSize (region c R) 2 2 (g n) (D₁ (g n)) (D₂ (g n)) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : Domain 3 → Mat 3,
      TendstoUniformlyOn (g ∘ σ) u atTop (closedBall c r) := by
  classical
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  let K := closedBall c r
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f := fun n => K.restrict (g n)
  let M := (ENNReal.ofReal (endpointConstant R) * C).toReal
  have hc (n) : Continuous (f n) := ((hs n).mono (closedBall_subset_ball hrR)).restrict
  have h (n : ℕ) (x y : K) : ‖f n x‖ ≤ M ∧ dist (f n x) (f n y) ≤ M * Real.sqrt (dist x y) :=
    endpoint_bounds (hr.trans hrs) hsR ((hs n).mono (ball_subset_ball hsR.le)) (hd n) hC (hb n)
      (closedBall_subset_ball hrs x.property) (closedBall_subset_ball hrs y.property)
  have he (x : K) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y, dist x y < δ → ∀ n, dist (f n x) (f n y) < ε := by
    have ht : Tendsto (fun t => M * Real.sqrt t) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_const (y := M)).mul Real.continuous_sqrt).tendsto (0 : ℝ)
    obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨δ,hδ,fun y hy n => (h n x y).2.trans_lt (hh (dist x y) ?_)⟩
    simpa [mem_ball, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hy
  obtain ⟨σ,hσ,v,-,hv⟩ := LimitBackground.uniform_subsequence (c := 0) (R := M) hc
    (fun n x => mem_closedBall_zero_iff.mpr (h n x x).1) he
  let u := fun x => if hx : x ∈ K then v ⟨x,hx⟩ else 0
  have hu : K.restrict u = v := by
    funext x
    simp [u, Set.restrict, x.property]
  refine ⟨σ,hσ,u,tendstoUniformlyOn_iff_restrict.mpr ?_⟩
  change TendstoUniformly (f ∘ σ) (K.restrict u) atTop
  rwa [hu]

/-- Uniform local H² control supplies one continuous limit and one
subsequence, valid simultaneously for all interior radii. -/
theorem compact (hρ : 0 < ρ) (hs : ∀ n, ContinuousOn (g n) (ball c ρ))
    (hd : ∀ r, 0 < r → r < ρ → ∀ n,
      OrderedData (region c r) 2 2 (g n) (D₁ (g n)) (D₂ (g n)))
    (hb : ∀ r, 0 < r → r < ρ → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      orderedSize (region c r) 2 2 (g n) (D₁ (g n)) (D₂ (g n)) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : Domain 3 → Mat 3, ContinuousOn u (ball c ρ) ∧
      ∀ r, 0 < r → r < ρ → TendstoUniformlyOn (g ∘ σ) u atTop (ball c r) := by
  let Q := {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ) < ρ}
  let P := fun (q : Q) (i : ℕ → ℕ) => ∃ v : Domain 3 → Mat 3,
    TendstoUniformlyOn (g ∘ i) v atTop (closedBall c (q.val : ℝ))
  have hex (q : Q) (i : ℕ → ℕ) (_ : StrictMono i) :
      ∃ k : ℕ → ℕ, StrictMono k ∧ P q (i ∘ k) := by
    obtain ⟨R,hqR,hRρ⟩ := exists_between q.property.2
    have hR := q.property.1.trans hqR
    obtain ⟨C,hC,hb'⟩ := hb R hR hRρ
    exact extract (g := g ∘ i) q.property.1 hqR
      (fun n => (hs (i n)).mono (ball_subset_ball hRρ.le))
      (fun n => hd R hR hRρ (i n)) hC (fun n => hb' (i n))
  have hsub (q : Q) (i : ℕ → ℕ) (_ : StrictMono i) (h : P q i)
      (k : ℕ → ℕ) (hk : StrictMono k) : P q (i ∘ k) := by
    obtain ⟨v,hv⟩ := h
    exact ⟨v,hv.seq_tendstoUniformlyOn k hk.tendsto_atTop⟩
  have htail (q : Q) (i : ℕ → ℕ) (_ : StrictMono i) (n : ℕ)
      (h : P q (fun j => i (n + j))) : P q i := by
    obtain ⟨v,hv⟩ := h
    refine ⟨v, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    rw [← map_add_atTop_eq_nat n, eventually_map]
    simpa only [Function.comp_apply, Nat.add_comm n] using Metric.tendstoUniformlyOn_iff.mp hv ε hε
  obtain ⟨σ,hσ,hlim⟩ := diagonal P hex hsub htail
  let u := fun x => limUnder atTop (fun n => g (σ n) x)
  have hu (r : ℝ) (hr : 0 < r) (hrρ : r < ρ) :
      TendstoUniformlyOn (g ∘ σ) u atTop (ball c r) := by
    obtain ⟨q,hrq,hqρ⟩ := exists_rat_btwn hrρ
    obtain ⟨v,hv⟩ := hlim ⟨q,hr.trans hrq,hqρ⟩
    have he : EqOn v u (closedBall c (q:ℝ)) := fun _ hx => (hv.tendsto_at hx).limUnder_eq.symm
    exact (hv.congr_right he).mono ((ball_subset_ball hrq.le).trans ball_subset_closedBall)
  refine ⟨σ,hσ,u,?_,hu⟩
  intro x hx
  obtain ⟨r,hxr,hrρ⟩ := exists_between (max_lt hρ (mem_ball.mp hx))
  obtain ⟨hr,hxr⟩ := max_lt_iff.mp hxr
  have hc := (hu r hr hrρ).continuousOn
    (Eventually.frequently (.of_forall fun n => (hs (σ n)).mono (ball_subset_ball hrρ.le)))
  exact (hc.continuousAt (isOpen_ball.mem_nhds (mem_ball.mpr hxr))).continuousWithinAt

/-- Uniform convergence controls both the L² error for interpolation
and the essential supremum in the conclusion. -/
theorem uniform_eLpNorm {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {f : ι → Domain 3 → E} {u : Domain 3 → E}
    (h : TendstoUniformlyOn f u l (ball c r)) (p : ℝ≥0∞) :
    Tendsto (fun n => eLpNorm (f n - u) p (volume.restrict (ball c r))) l (𝓝 0) := by
  let S := fun n => Morrey.supSize (ball c r) (f n - u)
  have hs : Tendsto S l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨δ,-,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ (ENNReal.ofReal_pos.mp hδ)] with n hn
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm, Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (ENNReal.ofReal_le_ofReal (hn x hx).le).trans hδε.le
  let μ := volume.restrict (ball c r)
  have hμ : μ univ ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
      rw [show μ = _ from rfl, Measure.restrict_apply_univ]
      exact measure_ball_lt_top.ne)
  have ht := ENNReal.Tendsto.mul_const hs (.inr hμ)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  refine eLpNorm_le_of_ae_enorm_bound (C := S n) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using le_iSup₂_of_le x hx le_rfl

end Curvature.Harmonic.FixedChart
