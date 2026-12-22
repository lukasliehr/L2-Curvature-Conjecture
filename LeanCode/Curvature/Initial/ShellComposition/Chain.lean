import Curvature.Initial.ShellComposition.Smooth
import Curvature.Initial.OverlapSpatial.Compose
import Curvature.Initial.OverlapCoefficients.Chart.Defs

/-!
# Restricting joint coefficient jets to a base parameter

Restrict after taking the explicit height, slope and angular partials.
An angular slot always has zero slope component, giving a small factor
before applying the mixed chain rule to the evaluated coefficients.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellComposition
open Parabolic.Graph (Field Ambient Label Plane)
open Parabolic.Interior (Event Q D)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open OverlapCoefficients (Domain chartA chartF)
open OverlapCylinder (ℓ ell_pos)
open RicciCoordinates (Mat)
open Sobolev (directional axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open SpatialRemainders (Source)
open OverlapSpatial (cost Known All Pure compose)

variable {Ω : Set Event} {x : Event} {n : ℕ} {u : Plane} {r : Event → ℝ}
    {f : Domain → ℝ} {K L η d : ℝ} {l : List Index}
    (hu : u ∈ ball (0:Plane) 1) (ho : IsOpen Ω) (hr : ContDiffOn ℝ ∞ r Ω)

def state (r : Event → ℝ) (ho : IsOpen Ω) (hr : ContDiffOn ℝ ∞ r Ω) :
    SpatialRemainders.Graph where
  r := r
  Ω := Ω
  O := univ
  opened := ho
  target := isOpen_univ
  smooth := hr
  into := fun _ _ => trivial

def fix (u : Plane) (l : List Index) (f : Domain → ℝ) (z : Source) :=
  directional (l.map dir) f (z,u)

def combined (v : List SpatialRemainders.Index) (l : List Index) :=
  (v.map fun i => (SpatialRemainders.direction i,(0:Plane))) ++ l.map dir

theorem combined_unit (v : List SpatialRemainders.Index) (l : List Index) :
    ∀ a ∈ combined v l, ‖a‖ ≤ 1 := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rcases i with (_|i)|(_|i) <;>
      simp [SpatialRemainders.direction,SpatialRemainders.B,SpatialRemainders.Y,
        SpatialRemainders.P,Prod.norm_def,Sobolev.norm_axis]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rcases i with (_|i)|i <;>
    simp [dir,SpatialRemainders.B,SpatialRemainders.P,Prod.norm_def,Sobolev.norm_axis]

include hu in
theorem restriction (hf : ContDiffOn ℝ ∞ f (univ ×ˢ ball (0:Plane) 1))
    (v : List SpatialRemainders.Index) (l : List Index) (z : Source) :
    directional (v.map SpatialRemainders.direction) (fix u l f) z =
      directional (combined v l) f (z,u) := by
  induction v generalizing z with
  | nil => rfl
  | cons i v ih =>
    rw [List.map_cons,directional,funext ih]
    have hc := (directional_smooth (isOpen_univ.prod isOpen_ball) hf (combined v l)).contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds (show (z,u) ∈ (univ : Set Source) ×ˢ
        ball (0:Plane) 1 from ⟨trivial,hu⟩))
    exact DFunLike.congr_fun (((hc.differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z u)).fderiv) (SpatialRemainders.direction i)

def Factor (l : List Index) (η d : ℝ) :=
  d = 1 ∨ (d = η ∧ ∃ j, Sum.inr j ∈ l)

def Outer (f : Domain → ℝ) (z : Domain) (n : ℕ) (L η : ℝ) :=
  (∀ a : List Domain, a.length ≤ n → (∀ v ∈ a, ‖v‖ ≤ 1) → |directional a f z| ≤ L) ∧
  ∀ a : List Domain, a.length ≤ n → (∀ v ∈ a, ‖v‖ ≤ 1) →
    (∃ v ∈ a, v.1.2.2 = 0) → |directional a f z| ≤ L*η

include hu ho hr

theorem compose_bound (hx : x ∈ Ω) (hk : 0 ≤ K) (hl : 0 ≤ L) (he : η ∈ Ioc 0 1)
    (h : ∀ a : Word, a.length ≤ n+2 → |jet a r x| ≤ K*η)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ ball (0:Plane) 1))
    (hb : Outer f (argument u r x) (n+2) L η) (h₂ : l.length ≤ 2) (hd : Factor l η d)
    (a : Word) (ha : a.length ≤ n) :
    |jet a (fun y => directional (l.map dir) f (argument u r y)) x| ≤ cost K L n * d := by
  have hh : Known (state r ho hr) x n n (K*η) := fun b h₁ _ => h b h₁
  have hd' : η ≤ d := by rcases hd with rfl|⟨rfl,_⟩; exact he.2; exact le_rfl
  refine compose (p := state r ho hr) hx hk hl he hh hd' (f := fix u l f)
    ?_ ?_ ?_ a ha ((Parabolic.Interior.Mixed.clocks_le a).trans ha)
  · exact (directional_smooth (isOpen_univ.prod isOpen_ball) hf (l.map dir)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => ⟨trivial,hu⟩)
  · intro v hv
    rw [restriction hu hf]
    exact hb.1 _ (by simp only [combined,List.length_append,List.length_map]; omega)
      (combined_unit v l)
  · intro v hv
    let b := v.map (Sum.inl : Letter → SpatialRemainders.Index)
    have h' : v.map OverlapSpatial.direct = b.map SpatialRemainders.direction := by
      rw [show b = v.map (Sum.inl : Letter → SpatialRemainders.Index) from rfl,List.map_map]
      rfl
    rw [h',restriction hu hf]
    have hl' : (combined b l).length ≤ n+2 := by
      simp only [combined,b,List.length_append,List.length_map]
      omega
    rcases hd with rfl|⟨rfl,j,hj⟩
    · rw [mul_one]
      exact hb.1 _ hl' (combined_unit b l)
    exact hb.2 _ hl' (combined_unit b l)
      ⟨dir (.inr j),List.mem_append.mpr (Or.inr (List.mem_map_of_mem hj)),rfl⟩

end Curvature.Initial.ShellComposition
