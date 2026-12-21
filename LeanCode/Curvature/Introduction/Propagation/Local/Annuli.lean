import Curvature.Introduction.Propagation.Local.Uniform
import Curvature.Introduction.Propagation.Graph.Coordinates
import Curvature.Registration.Pair.Choices

/-!
# Exterior truncations and one uniform bound

For Lemma 1.27 (`st:fe001-1:local`), choose the truncated wave
before selecting any lattice centre. Each colour therefore tests one
and the same metric. All dependence on the outer truncation disappears
before taking the increasing union on a fixed leaf.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Propagation
local notation "S" => 𝓘(ℝ,X)
universe u v w z

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open Einstein.EndWaves (Wave)

variable {s r a δ B ε Dχ : ℝ} {m : ℕ} (c : Harmonic.ExteriorChart D.metric s (25/8))

def patchTest (c : Harmonic.ExteriorChart D.metric s (25/8)) (r a δ B ε : ℝ) (m : ℕ) : Prop :=
  ∀ (u : J) (j : ℕ), j ≤ m → ∀ N : ℕ, r+10 < N →
    ∀ G : Einstein.X → Einstein.Sym 4,
      Wave m r (N+12) a δ B c.G (c.J D.k) G →
      ∀ n ∈ centers r N, ∃ f : X → ℝ, Height ε f ∧
        d.observerIntegral u j (patch c.y c.y.source n) ≤ ENNReal.ofReal (64^(j+5)) *
          ∫⁻ y in ball (center n) 2,
            ENNReal.ofReal (coordinateSq (Einstein.metric G) j (Einstein.point (f (y-center n)) y))

def colorBudget (B : ℝ) (j : ℕ) : ℝ≥0∞ :=
  8^3 * (ENNReal.ofReal (64^(j+5)) * ENNReal.ofReal B)

theorem tail_bound (hχ : ∀ x, ‖fderiv ℝ bump x‖ ≤ Dχ)
    (he : 0 < ε) (hea : ε ≤ a/2) (hed : (1+Dχ)*ε ≤ δ)
    (hw : ∀ R, r + 20 < R → ∃ G, Wave m r R a δ B c.G (c.J D.k) G)
    (hh : d.patchTest c r a δ B ε m) (u : J) (j : ℕ) (hj : j ≤ m) :
    d.observerIntegral u j (Green.endTail c.y (r+10)) ≤ colorBudget B j := by
  rw [d.observerIntegral_label]
  refine exhaustion c.y c.y.source ?_
  intro N hN
  obtain ⟨G,hG⟩ := hw (N+12) (by linarith)
  let Q (t : ℝ) (y : X) := ENNReal.ofReal (coordinateSq (Einstein.metric G) j (Einstein.point t y))
  have hq (g : X → ℝ) (hc : ContDiff ℝ 1 g) (ht : ∀ x, g x ∈ Icc (-a/2) (a/2))
      (hd : ∀ x, ‖fderiv ℝ g x‖ ≤ δ) : (∫⁻ x, Q (g x) x) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ (hG.graph g hc ht hd)
    exact Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i => ∫⁻ x, ENNReal.ofReal (coordinateSq (Einstein.metric G) i
        (Einstein.point (g x) x))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine (lintegral_mono_set (portion_cover c.y c.y.source r N)).trans
    ((finite_cover (patch c.y c.y.source) (centers r N)).trans ?_)
  refine graph_sum hχ he hea hed (centers r N) Q hq _ ?_
  intro n hn
  obtain ⟨f,hf,hb⟩ := hh u j hj N hN G hG n hn
  rw [d.observerIntegral_label] at hb
  exact ⟨f,hf,hb⟩

theorem finite_end (hs : 1 < s) (hr : s+2 < r) (hk : IsCompact c.y.sourceᶜ)
    (hχ : ∀ x, ‖fderiv ℝ bump x‖ ≤ Dχ)
    (he : 0 < ε) (hea : ε ≤ a/2) (hed : (1+Dχ)*ε ≤ δ)
    (hw : ∀ R, r + 20 < R → ∃ G, Wave m r R a δ B c.G (c.J D.k) G)
    (hh : d.patchTest c r a δ B ε m) (hJ : IsCompact (univ : Set J)) :
    (⨆ u : J, d.H u m) < ⊤ := by
  have hc : IsCompact (Green.endCap c.y (r+10)) :=
    (Green.comparable_cores D.metric c.chart c.target hk D.complete hs.le c.one
      (fun y hy => c.elliptic y (c.target.ge hy)) (by linarith : s < r+10)).1
  have ht (u : J) (_ : u ∈ (univ : Set J)) (j : ℕ) (hj : j ≤ m) :
      d.observerIntegral u j (Green.endCap c.y (r+10))ᶜ ≤ colorBudget B j := by
    rw [Green.endCap,compl_compl]
    exact d.tail_bound c hχ he hea hed hw hh u j hj
  simpa using d.finite_from_tail hc hJ (fun j _ => by unfold colorBudget; finiteness) ht

end Curvature.Development
