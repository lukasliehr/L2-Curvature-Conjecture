import Curvature.Optical.CutTrace.Setting
import Curvature.Optical.ParameterInverse
import Curvature.Angular.Frequency

/-!
# Signed optical branches on a positive initial time interval

Geometric inputs of `st:fd112-2:prefix`. The real phase stored in
the closed datum is U. Multiplication by the given sign recovers u.
Each graph chart is the restriction of the same three-dimensional
straightening for every level of this branch.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)

abbrev Labels := ℝ × X
abbrev Event := ℝ × Space
abbrev PlaneEvent := ℝ × X

def ratio (K₀ : ℝ) := max 2 K₀

theorem two_le_ratio (K₀ : ℝ) : 2 ≤ ratio K₀ := le_max_left _ _
theorem le_ratio (K₀ : ℝ) : K₀ ≤ ratio K₀ := le_max_right _ _
theorem one_le_ratio (K₀ : ℝ) : 1 ≤ ratio K₀ := one_le_two.trans (two_le_ratio _)

/-- Choice of graph coordinates in the plane orthogonal to w₀. -/
structure Axes (w₀ : Sphere) where
  a : Fin 2 → Space
  normal : ∀ i, ⟪a i,w₀.val⟫ = 0
  ortho : ∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0

/-- The spatial metric in the straightened coordinates is compared
against the Euclidean square sum in all three label directions. -/
def Straight (K₀ : ℝ) (g : BilinearField 𝓘(ℝ,Space) Space) (x : Labels → Space) : Prop :=
  ∀ y w : Labels,
    let v := fderiv ℝ x y w
    K₀⁻¹ * (w.1^2 + ‖w.2‖^2) ≤ g (x y) v v ∧
      g (x y) v v ≤ K₀ * (w.1^2 + ‖w.2‖^2)

/-- A positive-duration member of the family. The sign and direction
are indices, and all levels are taken in the same graph labels. -/
structure Branch (K₀ s : ℝ) (σ : Sign) (w₀ : Sphere) where
  time : s ∈ Ioc 0 1
  one : 1 ≤ K₀
  d : ClosedData 0 s Space Space
  full : ClosedData.cylinder 0 s Space ⊆ d.Ω
  o : d.Oriented
  x : ℝ × Labels → Space
  smooth : Slab.Smooth (Icc 0 s) x
  diffeo : ∀ t ∈ Icc 0 s, ∃ e : Labels ≃ₘ[ℝ] Space, ⇑e = fun y => x (t,y)
  phase : ∀ t ∈ Icc 0 s, ∀ y : Labels, d.U (t,x (t,y)) = y.1
  velocity : ∀ t ∈ Icc 0 s, ∀ y : Labels,
    HasDerivWithinAt (fun r => x (r,y))
      (d.ambient.n (t,x (t,y)) • (d.V (t,x (t,y))).2) (Icc 0 s) t
  axes : Axes w₀
  graph : ∀ (z : ℝ) (y : X) i, ⟪x (0,z,y),axes.a i⟫ = y i
  metric : ∀ t ∈ Icc 0 s, ∀ u v : Space,
    K₀⁻¹ * ‖v‖^2 ≤ d.ambient.h t u v v ∧ d.ambient.h t u v v ≤ K₀ * ‖v‖^2
  straight : ∀ t ∈ Icc 0 s, Straight K₀ (d.ambient.h t) (fun y => x (t,y))
  lapse : ∀ p ∈ ClosedData.cylinder 0 s Space, d.ambient.n p ∈ Icc (1/2:ℝ) 1

namespace Branch

variable {K₀ s t : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀)

local notation "S" => 𝓘(ℝ,Space)
local notation "W" => ClosedData.cylinder 0 s Space

def u (p : Event) : ℝ := σ.val * B.d.U p

theorem signed (p : Event) : σ.val * B.u p = B.d.U p := by
  rcases σ.property with h|h <;> simp [u,h]

theorem domain {p : Event} (hp : p ∈ W) : p ∈ B.d.domain := ⟨hp,B.full hp⟩

theorem optical {p : Event} (hp : p ∈ W) :
    let q := gradient S (B.d.ambient.h p.1) (fun y => B.u (p.1,y)) p.2
    let r := √(B.d.ambient.h p.1 p.2 q q)
    0 < r ∧ (B.d.ambient.n p)⁻¹ * derivWithin (fun t => B.u (t,p.2)) (Icc 0 s) p.1 =
      -σ.val * r := by
  have he : B.d.ambient.h p.1 p.2
      (gradient S (B.d.ambient.h p.1) (fun y => B.u (p.1,y)) p.2)
      (gradient S (B.d.ambient.h p.1) (fun y => B.u (p.1,y)) p.2) =
      B.d.ambient.h p.1 p.2 (B.d.gradU p) (B.d.gradU p) := by
    rcases σ.property with hs|hs
    · have h : (fun y => B.u (p.1,y)) = -(fun y => B.d.U (p.1,y)) := by
        funext y; simp [u,hs]
      rw [h,gradient,mvfderiv_neg,map_neg]
      change B.d.ambient.h p.1 p.2 (-B.d.gradU p) (-B.d.gradU p) = _
      rw [map_neg (B.d.ambient.h p.1 p.2),neg_apply,map_neg,neg_neg]
    · have h : (fun y => B.u (p.1,y)) = (fun y => B.d.U (p.1,y)) := by
        funext y; simp [u,hs]
      rw [h]
      rfl
  dsimp only
  rw [he]
  refine ⟨B.d.length_pos (B.domain hp),?_⟩
  rw [B.d.length (B.domain hp),ClosedData.TU]
  unfold u
  rw [derivWithin_const_mul_field]
  ring

def face (z : ℝ) (q : PlaneEvent) : Space := B.x (q.1,z,q.2)

theorem slice_smooth (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ (fun y => B.x (t,y)) := B.smooth.spatial ht

theorem slice_bijective (ht : t ∈ Icc 0 s) :
    Function.Bijective (fun y => B.x (t,y)) := by
  obtain ⟨e,he⟩ := B.diffeo _ ht
  rw [← he]
  exact e.bijective

theorem slice_injective (ht : t ∈ Icc 0 s) (y : Labels) :
    Function.Injective (fderiv ℝ (fun w => B.x (t,w)) y) := by
  intro u w huv
  by_contra hn
  have hp : 0 < (u-w).1^2 + ‖(u-w).2‖^2 := by
    rcases eq_or_ne (u-w).1 0 with h|h
    · have h₂ : (u-w).2 ≠ 0 := fun h₂ => hn (sub_eq_zero.mp (Prod.ext h h₂))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h₂))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have he := (mul_pos
    (inv_pos.mpr (zero_lt_one.trans_le B.one)) hp).trans_le (B.straight t ht y (u-w)).1
  dsimp only at he
  rw [map_sub,huv,sub_self] at he
  change (0:ℝ) < B.d.ambient.h t (B.x (t,y)) 0 0 at he
  rw [map_zero] at he
  exact lt_irrefl _ he

end Branch
end Curvature.Optical.Bootstrap
