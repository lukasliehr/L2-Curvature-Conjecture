import Curvature.WaveAtlas.Assignments.Placement
import Curvature.WaveAtlas.Product.Setting

/-!
# Representations and the translated wave fields

Definition `st:fd203-3:charts`. Use a separate label index for
the restricted end and one for each enlarged ball chart. Every
translated metric is defined on all spatial coordinates of its
original filled solution. The data on overlapping charts use
the same initial labels.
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

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (α : A) (k : D.Label)

def Ymap (p : ℝ × X) :=
  (Q.patch α (D.patch k)).Y (p.1,p.2+D.center k) - D.center k

def Xmap (p : ℝ × X) :=
  (Q.patch α (D.patch k)).Xinv (p.1,p.2+D.center k) - D.center k

def G (z : Einstein.X) :=
  Q.G α (D.patch k) (z + point 0 (D.center k))

def y (p : ℝ × Y) := D.Ymap Q α k (p.1,D.ψ k p.2)

def assigned (p : ℝ × Y) := point p.1 (D.y Q α k p)

structure Representations (D : Assignments L E) (Q : PatchFamily P C T J)
    (a : ℝ) (ha : 0 < a) where
  width : 2*a < T
  displacement : Flow.c Λ*T ≤ r/32
  metric : A → BilinearField A₄ (OpenSlab a Y)
  pull : ∀ α, Q.Representation a ha α (metric α)

theorem same_maps {i j : Index r H N₁} (he : (E.chart i).EqOnSource (E.chart j)) :
    D.Ymap Q α (some i) = D.Ymap Q α (some j) ∧
    D.Xmap Q α (some i) = D.Xmap Q α (some j) ∧
    D.G Q α (some i) = D.G Q α (some j) := by
  obtain ⟨hp,hc⟩ := D.consistent he
  refine ⟨?_,?_,?_⟩ <;> funext z
  · rw [Ymap,Ymap,Patch.Y,Patch.Y,hp,hc]
  · rw [Xmap,Xmap,Patch.Xinv,Patch.Xinv,hp,hc]
  · rw [G,G,hp,hc]

theorem end_map : D.Ymap Q α none = (Q.patch α none).Y := by
  funext z
  simp [Ymap,patch,center]

theorem end_metric : D.G Q α none = Q.G α none := by
  have he : point 0 0 = 0 := by
    ext i
    cases i using Fin.cases <;> simp
  funext z
  simp [G,patch,center,he]

theorem restricted_map (p : Center r H) (z : ℝ × X) :
    D.Ymap Q α (some (.inr p)) z =
      (Q.patch α none).Y (z.1,z.2+p.val) - p.val := by
  rw [Ymap,Patch.Y,Patch.Y,(D.restricted_center p).1,(D.restricted_center p).2]

theorem restricted_metric (p : Center r H) (z : Einstein.X) :
    D.G Q α (some (.inr p)) z = Q.G α none (z + point 0 p.val) := by
  rw [G,(D.restricted_center p).1,(D.restricted_center p).2]

end Curvature.WaveAtlas.Assignments
