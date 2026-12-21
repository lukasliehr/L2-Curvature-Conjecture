import Curvature.WaveAtlas.JetBounds.Entries
import Curvature.WaveAtlas.Construction.Constants
import Curvature.WaveAtlas.Images.Charts

/-!
# Uniform higher spacetime jets on the extended chart images

Theorem `st:a15-collar:wave` (3). A translation of a single
filled solution transfers the estimate on the whole closed slab.
The same solution works at every order, including order one where
the bound is independent of every higher input cap.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Sobolev (directional)
open Einstein (point Sym)
open Einstein.Filled (Packet required)
open Construction (Constants)
open JetBounds (entries)

theorem JetBounds.translate_word (u : Einstein.X) (vs : List Einstein.X) (f : Einstein.X → ℝ) :
    directional vs (fun z => f (z+u)) = fun z => directional vs f (z+u) := by
  induction vs with
  | nil => rfl
  | cons v l ih =>
    funext z
    rw [directional,ih]
    dsimp only
    rw [fderiv_comp_add_right]
    rfl

theorem JetBounds.translate (p : ℕ) (G : Einstein.X → Sym 4) (u z : Einstein.X) :
    entries p (fun w => G (w+u)) z = entries p G (z+u) := by
  ext a
  exact congrFun (translate_word u (List.ofFn (Sobolev.axis ∘ a.1))
    (fun w => (G w).val a.2.1 a.2.2)) z

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H Λ M t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {B : ℕ → ℝ} {c : Constants L Λ M}

theorem Construction.Constants.jet_one (c : Constants L Λ M) (B : ℕ → ℝ) :
    c.jet B 1 = c.jet 0 1 :=
  c.jet_congr (le_refl 1) (fun _ _ _ => by omega)

theorem JetBounds.packet_bound {G : Einstein.X → Sym 4} {d : ℝ}
    {h k : Einstein.ConstraintFields.Field}
    (hs : Packet c.lower c.aW d (fun i j => c.high i j
      (L.cutoffs.fillOrder M B (required i j))) h k G)
    {p : ℕ} (hp : 1 ≤ p) (ht : t ∈ Icc (-c.aW) c.aW) (x : X) :
    ‖entries p G (point t x)‖ ≤ c.jet B p :=
  slab_bound c.positive hs.solves.smooth (hs.high p hp 2 (by norm_num)) ht x

namespace Assignments

local notation "S" => 𝓘(ℝ,X)
variable [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {A : Type*} {P : Input L A Λ M B}
    (D : Assignments L E) (Q : PatchFamily P L.cutoffs c.T c.J) (α : A) (k : D.Label)

theorem jet_bound {d : ℝ} {h v : Einstein.ConstraintFields.Field}
    (hs : Packet c.lower c.aW d (fun i j => c.high i j
      (L.cutoffs.fillOrder M B (required i j))) h v (Q.G α (D.patch k)))
    {p : ℕ} (hp : 1 ≤ p) (ht : t ∈ Icc (-c.aW) c.aW) (x : X) :
    ‖entries p (D.G Q α k) (point t x)‖ ≤ c.jet B p := by
  unfold G
  rw [JetBounds.translate,point_add,add_zero]
  exact JetBounds.packet_bound hs hp ht _

end Assignments
end Curvature.WaveAtlas
