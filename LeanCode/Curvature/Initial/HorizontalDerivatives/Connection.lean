import Curvature.Initial.HorizontalDerivatives.Projection

/-!
# Tangential connection in the leaf chart

Differentiate the pullback of the metric and use the Koszul
identity. This gives the tangential connection even on a closed
face, where the ambient derivative is relative to the strip.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

def second (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (y u v : Plane) :=
  fderiv ℝ (F.push w s) y u v +
    Chart.christoffel (field g) (F.X w (s,y)) (F.push w s y u) (F.push w s y v)

include h

theorem push_smooth : ContDiff ℝ (∞:ℕ∞ω) P :=
  (F.chart w h.time).1.fderiv_right (by simp)

theorem second_symm (y u v : Plane) :
    second F g w s y u v = second F g w s y v u := by
  have ha := ((F.chart w h.time).1.contDiffAt (x := y)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [second,second,(ambient_metric h).christoffel_symm (mem_univ _)]
  exact congrArg (· + _) (ha.isSymmSndFDerivAt (by simp) u v)

theorem compatible (y u v z : Plane) :
    fderiv ℝ (field γ) y u v z =
      field g (φX y) (second F g w s y u v) (P y z) +
      field g (φX y) (second F g w s y u z) (P y v) := by
  have hg := ambient_metric h
  have hX := ((F.chart w h.time).1.differentiable (by simp) y).hasFDerivAt
  have hP := ((push_smooth h).differentiable (by simp) y).hasFDerivAt
  have hΓ := (((hg.smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ (φX y)))).differentiableAt
    (by simp)).hasFDerivAt.comp y hX)
  have he := (hΓ.clm_apply (Chart.hasFDerivAt_eval hP v)).clm_apply
    (Chart.hasFDerivAt_eval hP z)
  have hc := (((leaf_metric h).smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt
    (by simp)).hasFDerivAt
  have ht := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hc v) z
  have hh : (fun r => (field g ∘ φX) r (P r v) (P r z)) = fun r => field γ r v z :=
    funext fun r => F.push_pair w g h.time r v z
  rw [hh] at he
  have hd := DFunLike.congr_fun (ht.unique he) u
  change fderiv ℝ (field γ) y u v z =
    field g (φX y) (P y v) (fderiv ℝ P y u z) +
      (field g (φX y) (fderiv ℝ P y u v) (P y z) +
        fderiv ℝ (field g) (φX y) (P y u) (P y v) (P y z)) at hd
  rw [hd,hg.compatible (mem_univ _)]
  unfold second
  simp only [map_add,add_apply]
  rw [hg.symm _ (mem_univ _) (P y v) (fderiv ℝ P y u z),
    hg.symm _ (mem_univ _) (P y v) (Γ (φX y) (P y u) (P y z))]
  ring

theorem koszul (y u v z : Plane) :
    field γ y (Γ₀ y u v) z = field g (φX y) (second F g w s y u v) (P y z) := by
  rw [(leaf_metric h).christoffel_lower (mem_univ _),compatible h,compatible h,compatible h,
    second_symm h y v u,second_symm h y z u,second_symm h y z v]
  ring

theorem covariant {V : Ambient → Ambient} {Y : Plane → Plane}
    (hv : Smooth F w s V) (hy : ContDiff ℝ (∞:ℕ∞ω) Y)
    (he : ∀ t, V (φX t) = P t (Y t)) (y u z : Plane) :
    field g (φX y) (F.vectorD g w V (φX y) (P y u)) (P y z) =
      field γ y (fderiv ℝ Y y u + Γ₀ y u (Y y)) z := by
  have hd := ((push_smooth h).differentiable (by simp) y).hasFDerivAt.clm_apply
    (hy.differentiable (by simp) y).hasFDerivAt
  have hh : fderivWithin ℝ V (F.S w) (φX y) (P y u) =
      P y (fderiv ℝ Y y u) + fderiv ℝ P y u (Y y) := by
    rw [← pull_diff h.time hv y u,funext he,hd.fderiv]
    rfl
  rw [Phase.vectorD,hh,he,add_assoc]
  have hp : field g (φX y) (P y (fderiv ℝ Y y u)) (P y z) =
      field γ y (fderiv ℝ Y y u) z := F.push_pair w g h.time y _ z
  rw [map_add,add_apply,hp,map_add (field γ y),add_apply,koszul h]
  rfl

end Curvature.Initial.HorizontalDerivatives
