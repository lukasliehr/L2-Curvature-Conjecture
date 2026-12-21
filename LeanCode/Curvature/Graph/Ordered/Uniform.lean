import Curvature.Graph.Shifted
import Curvature.Graph.SmoothMap.Constants
import Curvature.Graph.SmoothMap.Depth
import Curvature.Graph.Ordered.Geometry.Parameters
import Curvature.Graph.Ordered.Branch

/-!
# Uniform choices for the ordered graphs

Theorem 28.15. First use the two low derivative caps to fix the
auxiliary atlas and the shift. The remaining choices are insensitive
to changes above the prescribed order n+3 for every n > 4/ε.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Weighted.Elliptic (JacobiData)
open Weighted.Elliptic.JacobiData (potential)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open SmoothMap (rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false


structure Parameters (Z : Plan L Λ M) where
  D : JacobiData Y
  he : D.endChart = Z.E.Φ
  hr : D.core.R₀ = Z.params.R
  ε : ℝ
  K : ℝ
  cJ : ℝ
  shift : ε ∈ Ioc (0:ℝ) (1/4)
  one : 1 ≤ K
  margin : cJ ∈ Ioc (0:ℝ) 1
  inverse : ∀ {g : BilinearField I Y} {hg : IsRiemannian I g} {k : BilinearField I Y},
    ∀ d : D.Member hg k, d.atlas.Shifted (potential hg k) (-1/2+ε) K cJ

namespace Parameters
variable {B₂ B₃ : ℝ} (p : Parameters Z)

theorem low (Z : Plan L Λ M) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) :
    ∃ p : Parameters Z, p.D = AEAtlas.fixed Z.E Z.c.lower Z.c.size h₂ h₃ := by
  let D := AEAtlas.fixed Z.E Z.c.lower Z.c.size h₂ h₃
  obtain ⟨he,hr⟩ := AEAtlas.end_eq Z.E Z.c.lower Z.c.size h₂ h₃
  obtain ⟨ε,K,c,hε,hK,hc,h⟩ := D.common_shift
  exact ⟨⟨D,he,hr,ε,K,c,hε,hK,hc,h⟩,rfl⟩

def choose (Z : Plan L Λ M) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) : Parameters Z :=
  (low Z h₂ h₃).choose

theorem member (Z : Plan L Λ M) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (e₂ : B 2 = B₂) (e₃ : B 3 = B₃) {A : Type u} (P : Input L A Λ M B) (α : A) :
    (choose Z h₂ h₃).D.Member (P.metric α) (P.k α) := by
  subst B₂ B₃
  unfold choose
  rw [(low Z h₂ h₃).choose_spec]
  exact AEAtlas.member P Z.band.enlarged α

def σ := -1/2 + p.ε

omit [NoncompactSpace Y] in
theorem shift_pos : -1/2 < p.σ := lt_add_of_pos_right _ p.shift.1

omit [NoncompactSpace Y] in
theorem range : p.σ ∈ Ico (-1/2:ℝ) 0 :=
  ⟨p.shift_pos.le,by unfold σ; linarith [p.shift.2]⟩

def ρ₁ := radius Z p.D p.range (SmoothMap.ρ Z p.D p.range)

omit [NoncompactSpace Y] in
theorem ρ₁_pos : 0 < p.ρ₁ := radius_pos Z p.D p.range (SmoothMap.ρ_pos _ _ _)

def C (B : ℕ → ℝ) :=
  max (max p.K (heightCost Z p.D p.range))
    (max (SmoothMap.M₁.{u,v} Z B p.D p.range) (SmoothMap.M₂.{u,v} Z B p.D p.range))

theorem bounds (B : ℕ → ℝ) :
    p.K ≤ p.C.{u,v} B ∧ heightCost Z p.D p.range ≤ p.C.{u,v} B ∧
    SmoothMap.M₁.{u,v} Z B p.D p.range ≤ p.C.{u,v} B ∧
    SmoothMap.M₂.{u,v} Z B p.D p.range ≤ p.C.{u,v} B :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

theorem C_ge (B : ℕ → ℝ) : 1 ≤ p.C.{u,v} B := p.one.trans (p.bounds.{u,v} B).1

theorem C_congr {n : ℕ} (hn : 4/p.ε < (n:ℝ)) {B B' : ℕ → ℝ}
    (h : ∀ j, 3 ≤ j → j ≤ n+3 → B j = B' j) : p.C.{u,v} B = p.C.{u,v} B' := by
  have he := SmoothMap.bounds_congr.{u,v} p.D p.range Z (B := B) (B' := B')
    (fun j hj hj' => h j hj (hj'.trans (SmoothMap.depth_bound p.shift hn)))
  unfold C
  rw [he.1,he.2]

def width (B : ℕ → ℝ) := aG (T Z/4) p.ρ₁ (p.C.{u,v} B) p.cJ

def closedRadius (B : ℕ → ℝ) := Rectangle.radius p.ρ₁ (p.C.{u,v} B)

theorem width_pos (B : ℕ → ℝ) : 0 < p.width.{u,v} B :=
  aG_pos (div_pos (T_pos Z) (by norm_num)) p.ρ₁_pos (p.C_ge.{u,v} B) p.margin.1

theorem width_le (B : ℕ → ℝ) : p.width.{u,v} B ≤ T Z/4/2 := aG_le ..

theorem uniform {n : ℕ} (hn : 4/p.ε < (n:ℝ)) {B B' : ℕ → ℝ}
    (h : ∀ j, 3 ≤ j → j ≤ n+3 → B j = B' j) :
    p.C.{u,v} B = p.C.{u,v} B' ∧ p.closedRadius.{u,v} B = p.closedRadius.{u,v} B' ∧
    p.width.{u,v} B = p.width.{u,v} B' := by
  simp only [closedRadius,width,p.C_congr.{u,v} hn h,and_self]

end Parameters
end Curvature.Graph.Ordered
