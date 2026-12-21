import Curvature.Graph.Ordered.Clock.Evaluation
import Curvature.Graph.Ordered.Clock.Restriction
import Curvature.Graph.Ordered.Geometry.First
import Curvature.Graph.Ordered.Branch

/-!
# Height and speed of the ordered implicit branch

The branch lives on the full contraction interval. Restrict its
joint smooth representative to the smaller interval in part (4)
of `st:a15-graph:ordered`, preserving the same point evaluation.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation Curvature.WaveAtlas.Local
open scoped Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {δ ρs C cJ : ℝ} {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

open Rectangle (openSet pair width)

variable (Z : Plan L Λ M) (D : JacobiData Y)
    (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k)
    {F : Rectangle.Domain (D.core.XSpace δ) → Y₀} {J : D.core.XSpace δ ≃L[ℝ] Y₀}
    (B : Rectangle.Data (T Z/4) (radius Z D hd ρs) C F J)


def graphInterval (a ρ C cJ : ℝ) : Opens ℝ := ⟨Ioo (-aS a ρ C cJ) (aS a ρ C cJ),isOpen_Ioo⟩

theorem abs_lt_aG {a ρ : ℝ} (t : graphInterval a ρ C cJ) : |t.val| < aG a ρ C cJ := by
  have ht : |t.val| < aG a ρ C cJ / 2 := abs_lt.mpr t.property
  linarith [abs_nonneg t.val]

local notation "J₀" => graphInterval (T Z/4) (radius Z D hd ρs) C cJ

def height (cJ : ℝ) (q : graphInterval (T Z/4) (radius Z D hd ρs) C cJ × Y) :
    Z.params.interval :=
  ⟨q.1.val + rep D hd d (B.branch q.1) q.2,
    in_collar Z D hd d (B.branch_inside_aG (abs_lt_aG q.1)) q.2⟩

theorem height_apply (t : J₀) (y : Y) :
    (height Z D hd d B cJ (t,y)).val = t.val + rep D hd d (B.branch t) y := rfl

theorem height_smooth
    (hJoint : ContMDiffOn A₄ R₁ ∞
      (fun z : ℝ × Y => z.1 + rep D hd d (B.branch z.1) z.2)
      (Ioo (-(width (T Z/4) (radius Z D hd ρs) C)) (width (T Z/4) (radius Z D hd ρs) C) ×ˢ univ)) :
    ContMDiff A₄ R₁ ∞ (height Z D hd d B cJ) := by
  apply restrict_joint hJoint _ (fun _ => rfl)
  exact fun t ht => abs_lt.mp ((abs_lt_aG (⟨t,ht⟩ : J₀)).trans_le (aG_width ..))

theorem height_ordered [CompleteSpace Y₀]
    (hf : ContDiffOn ℝ ∞ F (openSet _ (T Z/4) (radius Z D hd ρs)))
    (hc : 0 < cJ)
    (hJoint : ContMDiffOn A₄ R₁ ∞
      (fun z : ℝ × Y => z.1 + rep D hd d (B.branch z.1) z.2)
      (Ioo (-(width (T Z/4) (radius Z D hd ρs) C)) (width (T Z/4) (radius Z D hd ρs) C) ×ˢ univ))
    (hspeed : ∀ t, |t| < aG (T Z/4) (radius Z D hd ρs) C cJ →
      ∀ y, cJ/2 ≤ 1 + rep D hd d (deriv B.branch t) y) :
    Clock.Ordered X (height Z D hd d B cJ) := by
  have h := height_smooth Z D hd d B (cJ := cJ) hJoint
  refine ⟨ordConnected_Ioo,h,?_⟩
  rintro ⟨s,y⟩
  have hs := abs_lt_aG s
  have he := B.height_deriv hf (hs.trans_le (aG_width ..)) (evaluation Z D hd d y)
  have hu := speed_eq h s y (g := fun r => r + evaluation Z D hd d y (B.branch r))
    (fun r => height_apply Z D hd d B r y) he
  rw [evaluation_apply] at hu
  exact ((half_pos hc).trans_le (hspeed s hs y)).trans_eq hu.symm

end Curvature.Graph.Ordered
