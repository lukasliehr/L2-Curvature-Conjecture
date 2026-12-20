import Curvature.Harmonic.Flat.Extension.Step

/-!
# Developing a flat metric space from a base point

Extension step of `sc:harmonic:flat-development`. For a fixed target
radius use the same positive step for all intermediate maps. Agreement
with the initial inverse chart near zero gives compatibility across the
different target radii.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y : Type*} [MetricSpace Y] {p : Y} {r h R : ℝ} {f : X → Y}

private theorem extend_steps (hc : Charts Y) (hh : 0 < h)
    (hy : ∀ y ∈ Metric.closedBall p R, ChartAtRadius y h) (n : ℕ)
    (hr : 0 < r) (hf : Local f (ball 0 r)) (hp : f 0 = p) (hn : R ≤ r + n * h) :
    ∃ G : X → Y, Local G (ball 0 R) ∧ G =ᶠ[𝓝 0] f := by
  induction n generalizing f r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    exact ⟨f,hf.mono isOpen_ball (ball_subset_ball hn),EventuallyEq.rfl⟩
  | succ n ih =>
    rcases le_total R r with hs | hs
    · exact ⟨f,hf.mono isOpen_ball (ball_subset_ball hs),EventuallyEq.rfl⟩
    have hu (u : X) (hu : u ∈ ball (0 : X) r) : ChartAtRadius (f u) h := by
      apply hy
      rw [mem_closedBall, ← hp]
      exact (hf.dist_le (convex_ball _ _) hu (mem_ball_self hr)).trans
        ((mem_ball.mp hu).le.trans hs)
    obtain ⟨F,hF,he⟩ := hf.enlarge hc hr hh hu
    have he' := he.eventuallyEq_of_mem (ball_mem_nhds _ hr)
    have hn' : R ≤ r + h + n * h := by
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      linarith
    obtain ⟨G,hG,hG'⟩ := ih (add_pos hr hh) hF (he'.eq_of_nhds.trans hp) hn'
    exact ⟨G,hG,hG'.trans he'⟩

theorem Local.extend_radius (hf : Local f (ball 0 r)) (hc : Charts Y) (hr : 0 < r)
    (hk : IsCompact (Metric.closedBall (f 0) R)) :
    ∃ G : X → Y, Local G (ball 0 R) ∧ G =ᶠ[𝓝 0] f := by
  obtain ⟨h,hh,hy⟩ := hc.uniform_radius hk
  obtain ⟨n,hn⟩ := exists_nat_gt (R/h)
  exact extend_steps hc hh hy n hr hf rfl
    (((div_lt_iff₀ hh).mp hn).le.trans (le_add_of_nonneg_left hr.le))

/-- The development is constructed before using any chain or growth
hypothesis. It need only be locally distance preserving at this stage. -/
theorem development (hc : Charts Y) (p : Y)
    (hk : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall p R)) :
    ∃ Φ : X → Y, Φ 0 = p ∧ Local Φ univ := by
  letI : Nonempty Y := ⟨p⟩
  obtain ⟨r,hr,φ,hφ,hd,hs⟩ := hc p
  obtain ⟨f,hf,hdf,_,_⟩ := hd.chart_inverse hr hφ hs
  have he (n : ℕ) : ∃ G : X → Y, Local G (ball 0 (n+1 : ℝ)) ∧ G =ᶠ[𝓝 0] f := by
    apply (hdf.toLocal isOpen_ball).extend_radius hc hr
    rw [hf]
    exact hk _ (by positivity)
  choose G hG hG' using he
  let U := fun n : ℕ => ball (0 : X) (n+1 : ℝ)
  have heq (i j : ℕ) : EqOn (G i) (G j) (U i ∩ U j) :=
    (hG i).eqOn_inter (hG j) hc isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
      ⟨mem_ball_self (by positivity),mem_ball_self (by positivity)⟩ ((hG' i).trans (hG' j).symm)
  have hcov (x : X) (_ : x ∈ univ) : ∃ n, x ∈ U n :=
    mem_iUnion.mp ((iUnion_ball_nat_succ (0 : X)).symm ▸ mem_univ x)
  obtain ⟨Φ,hΦ,hΦ'⟩ := Local.glue hG heq isOpen_univ hcov
  have h₀ : (0 : X) ∈ U 0 := mem_ball_self (by norm_num)
  exact ⟨Φ,(hΦ' 0 h₀).trans ((hG' 0).eq_of_nhds.trans hf),hΦ⟩

end Curvature.Harmonic.Flat
