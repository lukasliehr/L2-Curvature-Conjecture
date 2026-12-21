import Curvature.Introduction.Propagation.Local.Annuli
import Curvature.Introduction.Propagation.Local.Physical

/-!
# One comparison time for every exterior truncation

For Lemma 1.27 (`st:fe001-1:local`), choose the end chart, the wave
constants and the cutoff tolerance before restricting the
development. Neither the order of the exhaustion nor the number of
centres enters the choice of time.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Propagation
open Harmonic (X)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
local notation "E₄" => 𝓡 4
open Einstein.EndWaves (Wave)
open Weighted.TensorChange (Comparable)
open Registration.SmallGraph (delta delta_pos)

structure Control (D : MaximalData) (m : ℕ) where
  s : ℝ
  chart : Harmonic.ExteriorChart D.metric s (25/8)
  r : ℝ
  a : ℝ
  δ : ℝ
  B : ℝ
  Dχ : ℝ
  ε : ℝ
  end_radius : 1 < s
  compact : IsCompact chart.y.sourceᶜ
  buffer : s+2 < r
  time : 0 < a
  coeff : 1 ≤ B
  cutoff : ∀ x, ‖fderiv ℝ bump x‖ ≤ Dχ
  small : ε ∈ Ioc 0 1
  height : ε ≤ a/2
  slope : (1+Dχ)*ε ≤ δ
  comparable : ∀ y ∈ Weighted.exterior s, Comparable (chart.G y) 4⁻¹ 4
  waves : ∀ R, r + 20 < R → ∃ G, Wave m r R a δ B chart.G (chart.J D.k) G

namespace Control

variable {D : MaximalData} {m : ℕ}

theorem exists_control (he : D.AsymptoticallyFlat) (hm : 1 ≤ m) (hP : D.P m < ⊤) :
    Nonempty (Control D m) := by
  obtain ⟨s,c,r,a,δ,B,hs,hk,hr,ha,hδ,hB,hc,hw⟩ :=
    Einstein.EndWaves.waves D he hm hP
  obtain ⟨Dχ,hD,hχ⟩ := bump_bound
  let ε := min 1 (min (a/2) (δ/(1+Dχ)))
  have he : 0 < ε := by unfold ε; positivity
  have hh : ε ≤ a/2 ∧ ε ≤ δ/(1+Dχ) := le_min_iff.mp (min_le_right _ _)
  exact ⟨⟨s,c,r,a,δ,B,Dχ,ε,hs,hk,hr,ha,hB,hχ,⟨he,min_le_left _ _⟩,hh.1,
    (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh.2),hc,hw⟩⟩

variable (C : Control D m)

def duration (A : ℝ) := Registration.SmallGraph.delta C.a C.ε A C.B

theorem duration_pos {A : ℝ} (hA : 0 ≤ A) : 0 < C.duration A :=
  delta_pos C.time C.small.1 hA C.coeff

end Control

open Registration
open Registration.Scalar (Target)
open Temporal (inclusion)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "D₄" => 𝓘(ℝ,Target)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace TimeCut.Half M] [IsManifold L ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField L M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D L J g t ι F) {b a A B ε : ℝ}
variable [MeasurableSpace M] [BorelSpace M]

include d in
theorem acceleration {C : ℝ} (hd : d.Smooth) (had : d.Admissible)
    (he : D.AsymptoticallyFlat) (hl : d.Provisional C C⁻¹ univ) (p : M) :
    √(g p (d.normalAcceleration p) (d.normalAcceleration p)) ≤
      Green.LogLapse.lapseCost C hl.positive := by
  let s : J := ⟨t p,d.space.slab.values p⟩
  exact (d.normalAcceleration_length hd s ⟨p,rfl⟩).trans_le
    (d.physical_acceleration he (.inl had) hl s (mem_univ _) _)

end Curvature.Propagation
