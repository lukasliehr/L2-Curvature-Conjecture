import Curvature.ClassicalLapse.InitialCharts.Core
import Curvature.Restart.SeedAtlas
import Curvature.Terminal.Entry.FixedAtlas

/-!
# A fixed atlas from one initial end

Proposition `st:a3-initial-atlas:fixed`. The comparison in the end chart makes
the caps beyond the first radius compact and the labels noncompact. A finite
family of balls whose closed balls lie in larger chart images covers the outer
cap, and compactness bounds the smooth arrays of the datum on them at every
order. The assembly of the fixed atlas then applies to the constant family.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Entry

open ClassicalLapse.InitialCharts (Patch)
open Final (UniformCover)
open Green (endCap)
open Harmonic (X metricMatrix)
open Weighted (MemSobolev MemWeighted exterior)
open Weighted.TensorChange (Comparable)
open WaveAtlas (Layout array derivative deviation higherSize)

local notation "S₃" => 𝓘(ℝ,X)

variable {D : MaximalData}

/-! ### A uniform cover of a compact set for one datum -/

/-- All derivatives of a smooth field on the larger chart image are bounded on the ball. -/
theorem patch_bound (P : Patch D) {k : BilinearField S₃ D.M}
    (hk : ContDiffOn ℝ ∞ (metricMatrix P.outer k) P.outer.target) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ P.chart.target, ‖Restart.D j (metricMatrix P.chart k) x‖ ≤ B := by
  have hc := Restart.D_continuous (Ω := ⟨P.outer.target,P.outer.open_target⟩) hk j
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:X) 2).image_of_continuousOn
    (hc.mono P.buffer).norm).isBounded.bddAbove
  refine ⟨max B 0,le_max_right _ _,fun x hx => ?_⟩
  rw [P.target] at hx
  exact (hB ⟨x,ball_subset_closedBall hx,rfl⟩).trans (le_max_left _ _)

/-- Finitely many balls cover a compact set, with common bounds for both arrays of the datum. -/
theorem compact_cover {K : Set D.M} (hK : IsCompact K) :
    ∃ (N : ℕ) (ξ : Fin N → OpenPartialHomeomorph D.M X), ∀ ι : Type*,
      UniformCover K (fun _ : ι => D.g) (fun _ => D.k) ξ := by
  obtain ⟨N,P,hP⟩ := Patch.cover hK
  choose c hc using fun i => (P i).comparable
  have hd (i : Fin N) := Development.EndCurvature.chart_data D.metric (P i).atlas D.k_regular
  choose Bg hBg hg using fun j i => patch_bound (P i) (hd i).metric j
  choose Bk hBk hk using fun j i => patch_bound (P i) (hd i).second j
  have h₁ (i : Fin N) : 0 ≤ c i := zero_le_one.trans (hc i).one
  refine ⟨N,fun i => (P i).chart,fun ι => ⟨fun i => (P i).chart_atlas,fun p hp => ?_,
    ⟨1 + ∑ i, c i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h₁ i),
      fun i _ x hx => ?_⟩,fun j => ⟨∑ i, (Bg j i + Bk j i),
      Finset.sum_nonneg fun i _ => add_nonneg (hBg j i) (hBk j i),fun i _ x hx => ?_⟩⟩⟩
  · obtain ⟨i,hi⟩ := hP p hp
    exact mem_iUnion.mpr ⟨i,hi.1⟩
  · refine matrix_mono (zero_lt_one.trans_le (hc i).one) (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun i _ => h₁ i) (Finset.mem_univ i))) fun v => ?_
    rw [Harmonic.metric_quadratic]
    exact (hc i).bound x ((P i).chart.image_source_eq_target.ge hx) v
  · have hs := Finset.single_le_sum (f := fun i => Bg j i + Bk j i)
      (fun i _ => add_nonneg (hBg j i) (hBk j i)) (Finset.mem_univ i)
    exact ⟨(hg j i x hx).trans ((le_add_of_nonneg_right (hBk j i)).trans hs),
      (hk j i x hx).trans ((le_add_of_nonneg_left (hBg j i)).trans hs)⟩

/-! ### The end and the compact caps -/

section End
variable {x : OpenPartialHomeomorph D.M X} {s₀ l : ℝ}

/-- The comparison in the end chart gives noncompact labels and compact caps. -/
theorem initial_caps (hs₀ : 0 < s₀) (hx : x ∈ maximalAtlas S₃ ∞ D.M) (hK : IsCompact x.sourceᶜ)
    (ht : x.target = (exterior s₀ : Set X)) (hl : 1 ≤ l)
    (hc : ∀ y ∈ exterior s₀, Comparable (metricMatrix x D.g y) l⁻¹ l) :
    NoncompactSpace D.M ∧ ∀ a, s₀ < a → IsCompact (endCap x a) := by
  have hq (y : X) (hy : y ∈ exterior s₀) (v : X) :
      l⁻¹ * ‖v‖^2 ≤ Atlas.coefficients x D.g y v v ∧
        Atlas.coefficients x D.g y v v ≤ l * ‖v‖^2 := by
    rw [← Harmonic.metric_quadratic]
    exact hc y hy v
  have h (a : ℝ) (ha : s₀ < a) := Green.compact_caps D.metric hx ht hs₀ ha hl
    (fun y hy v => (hq y (ht.le hy) v).2) le_rfl (fun y hy v => (hq y hy v).1) hK D.complete
  exact ⟨not_compactSpace_iff.mp (h (s₀+1) (lt_add_one _)).2.2.2,fun a ha => (h a ha).2.1⟩

/-- The initial memberships are the uniform tests of a constant family. -/
theorem initial_uniform {a : ℝ} (hl : 1 ≤ l)
    (hc : ∀ y ∈ exterior a, Comparable (metricMatrix x D.g y) l⁻¹ l)
    (hg : MemWeighted (exterior a) 2 (-1/2) (deviation x D.g))
    (hk : MemWeighted (exterior a) 1 (-3/2) (array x D.k))
    (hq : ∀ q, MemSobolev (exterior a) q (derivative x D.g) ∧
      MemSobolev (exterior a) q (array x D.k)) (ι : Type*) :
    UniformEnd x a (fun _ : ι => D.g) (fun _ => D.k) :=
  ⟨⟨l,hl,fun _ => hc⟩,
    ⟨_,ENNReal.toReal_nonneg,fun _ =>
      (ENNReal.ofReal_toReal (ENNReal.add_lt_top.mpr ⟨hg.2,hk.2⟩).ne).ge⟩,
    fun q => ⟨_,ENNReal.toReal_nonneg,fun _ =>
      (ENNReal.ofReal_toReal (ENNReal.add_lt_top.mpr ⟨(hq q).1.2,(hq q).2.2⟩).ne).ge⟩⟩

/-! ### The fixed atlas -/

variable {K₀ : Set D.M} (hK₀ : IsCompact K₀) (hs₀ : 1 ≤ s₀) (hx : x ∈ maximalAtlas S₃ ∞ D.M)
    (hs : x.source = K₀ᶜ) (ht : x.target = (exterior s₀ : Set X)) (hl : 1 ≤ l)
    (hc : ∀ y ∈ exterior s₀, Comparable (metricMatrix x D.g y) l⁻¹ l)
    (hg : MemWeighted (exterior (s₀+1)) 2 (-1/2) (deviation x D.g))
    (hk : MemWeighted (exterior (s₀+1)) 1 (-3/2) (array x D.k))
    (hq : ∀ q, MemSobolev (exterior (s₀+1)) q (derivative x D.g) ∧
      MemSobolev (exterior (s₀+1)) q (array x D.k))
include hK₀ hs₀ hx hs ht hl hc hg hk hq

/-- **A fixed atlas from one initial end.** The labels are noncompact. The end chart restricted
to radius `s₀+1` and finitely many core charts of scale one with extensions across their compact
closures form a controlled atlas, with one mixed bound and one bound for each order. -/
theorem initial_atlas :
    NoncompactSpace D.M ∧ ∃ (N : ℕ) (L : Layout D.M 1 (s₀+1) N) (Λ M : ℝ) (B : ℕ → ℝ),
      Nonempty (Restart.SeedAtlas L Λ) ∧ L.K = endCap x (s₀+1) ∧ L.Φ = tailChart x (s₀+1) ∧
      L.Controlled D.g Λ ∧ L.MixedBound D.g D.k M ∧ (∀ j, 0 ≤ B j) ∧
      ∀ j, higherSize (exterior (s₀+1)) L.Φ D.g D.k j ≤ ENNReal.ofReal (B j) ∧
        ∀ i, higherSize (Weighted.ball 2) (L.φ i) D.g D.k j ≤ ENNReal.ofReal (B j) := by
  obtain ⟨hn,hcap⟩ := initial_caps (by linarith) hx (by rwa [hs,compl_compl]) ht hl hc
  obtain ⟨n,ξ,hξ⟩ := compact_cover (hcap (s₀+1+3) (by linarith))
  obtain ⟨N,L,Λ,M,hΛ,-,hK,hL,he,hcon,-,hm,hB⟩ := fixed_atlas (fun _ : Unit => D.metric)
    (fun _ => D.regular) hs₀ (lt_add_one s₀) hx ht (hcap _ (lt_add_one s₀))
    (hcap _ (by linarith)) (hξ Unit) (initial_uniform hl
      (fun y hy => hc y ((lt_add_one s₀).trans hy)) hg hk hq Unit)
  choose B hB₀ hB using hB
  exact ⟨hn,N,L,Λ,M,B,⟨⟨hΛ,fun i => (he i).some⟩⟩,hK,hL,hcon (),hm (),hB₀,fun j => hB j ()⟩

/-- The same atlas as a common input of the forward construction, for any index set. -/
theorem initial_input (ι : Type*) :
    ∃ (_ : NoncompactSpace D.M) (N : ℕ) (L : Layout D.M 1 (s₀+1) N) (Λ M : ℝ) (B : ℕ → ℝ)
      (P : WaveAtlas.Input L ι Λ M B), L.K = endCap x (s₀+1) ∧ L.Φ = tailChart x (s₀+1) ∧
      ∀ i, P.datum i = D := by
  obtain ⟨hn,N,L,Λ,M,B,⟨seed⟩,hK,hL,hcon,hm,hB₀,hB⟩ :=
    initial_atlas hK₀ hs₀ hx hs ht hl hc hg hk hq
  exact ⟨hn,N,L,Λ,M,B,{
    toSeed := seed
    size := hm.nonneg
    higher := hB₀
    g := fun _ => D.g
    k := fun _ => D.k
    metric := fun _ => D.metric
    complete := fun _ => D.complete
    regular := fun _ => D.regular
    symmetric := fun _ => D.symmetric
    constraints := fun _ => D.constraints
    controlled := fun _ => hcon
    mixed := fun _ => hm
    core_orders := fun _ i j => by
      rw [mul_one]
      exact (hB j).2 i
    end_orders := fun _ j => (hB j).1 },hK,hL,fun _ => rfl⟩

end End
end Curvature.Terminal.Entry
