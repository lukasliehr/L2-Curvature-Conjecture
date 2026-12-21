import Curvature.WaveAtlas.Images.Metric
import Curvature.WaveAtlas.Translation

/-!
# Vacuum and coordinate wave identities

Apply translation invariance only after returning to the original
filled metric. On the full chart image the flow stays in the vacuum
part. On a ball, the same translated formula supplies an extension
throughout the larger 13r/8 ball at every allowed time.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Einstein (point spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (ha : 0 < a) (hT : 2*a < T)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) (k : D.Label)


def WaveAt (z : Einstein.X) :=
  Chart.ricci (Einstein.metric (D.G Q α k)) z = 0 ∧
    ∀ i, Einstein.scalarWave (D.G Q α k) (Einstein.coordinate i) z = 0

theorem equations {z : Einstein.X}
    (hz : z + point 0 (D.center k) ∈ Einstein.NormalFlow.slab (2*T)
      (Domains.Ω r R (D.patch k))) :
    D.WaveAt Q α k z := by
  let V := Q.patch α (D.patch k)
  constructor
  · unfold G; rw [Translation.ricci]
    exact V.vacuum _ hz
  · intro i
    unfold G; rw [Translation.wave]
    exact V.wave _ hz i

include hT hc in
theorem target_wave {z : Einstein.X} (hz : z ∈ (D.chart Q a ha α k).target) :
    D.WaveAt Q α k z :=
  D.equations Q α k (D.target_stays Q ha hT hc α k hz)

include ha hT in
theorem extension (z : Einstein.X) (hz : z ∈ Einstein.NormalFlow.slab (2*a) (D.vacuumRegion k)) :
    D.WaveAt Q α k z := by
  apply D.equations
  have ht : z 0 ∈ Ioo (-(2*T)) (2*T) :=
    Ioo_subset_Ioo (by linarith : -(2*T) ≤ -(2*a)) (by linarith : 2*a ≤ 2*T) hz.1
  rw [← Einstein.point_spacePart z,point_add,add_zero,Einstein.NormalFlow.point_mem]
  exact ⟨ht,D.vacuum_inside k hz.2⟩

end Curvature.WaveAtlas.Assignments
