import Curvature.Initial.ShellOuter.Basic
import Curvature.Initial.ShellRound.Smooth

/-!
# From ordered shell jets to the cap phase test

In the radial extension the Christoffel correction on two tangent
directions vanishes. The cap's multi-index chooses one Cartesian word
in the ordered array, retaining the entire angular square sum.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold ENNReal
noncomputable section

namespace Curvature.Initial.ShellOuter
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (Frame frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (Phase Chosen Result actual V F band region)
open Sobolev (directional classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D C η : ℝ}
    {g k : Field} {u : Seed} {w : Sphere}

open Cap.Outer (angular angularSize)
open Extension.Classical (classicalPartial)
open Weighted (degree)
local notation "I" => ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2)

theorem close (u : Seed) (w : Sphere) (x : Ambient) :
    ‖classicalGradient (fun y => u (y,w)) x - w.val‖ =
      ‖Optical.Dx u w x - innerSL ℝ w.val‖ := by
  have he : Optical.Dx u w x = innerSL ℝ (classicalGradient (fun y => u (y,w)) x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    rw [innerSL_apply_apply]
    conv_rhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Optical.Dx,classicalGradient,axis,EuclideanSpace.inner_single_right]
  rw [he,← map_sub,innerSL_apply_norm]

theorem angular_eq (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) {l : ℕ} (a : Fin l → Fin 2)
    (hl : l ≤ 2) :
    angular (frame w) u (List.ofFn a) = ShellRound.component u w a := by
  funext x
  interval_cases l
  · rw [ShellRound.component_zero,List.ofFn_zero,Cap.Outer.angular_zero]
  · rw [ShellRound.component_one,angular,List.ofFn_succ,List.ofFn_zero]
    rfl
  rw [ShellRound.component_two (hu (x,w)),angular,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => u (x,z)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have he := AngularChain.extension (hc w)
  have hd := (he.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact DFunLike.congr_fun
    (Chart.hasFDerivAt_eval hd.hasFDerivAt (frame w (a 1)).val).fderiv (frame w (a 0)).val

theorem angular_le (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) (w : Sphere)
    (a : Weighted.Index) {l : ℕ} (hl : l ≤ 2) (x : Ambient) :
    angularSize (frame w) u a l x ≤ ShellRound.length u w (degree a) l x := by
  let s := Mixed.word a
  have hd : s.length = degree a := by
    have hh := (Sobolev.coordinateDirections_perm s).length_eq
    rw [List.length_map,Sobolev.coordinateDirections_length,
      show Sobolev.multiplicity s = a from Mixed.multiplicity_word a] at hh
    exact hh
  rw [← hd]
  apply Real.sqrt_le_sqrt
  refine le_trans (b := ∑ b : Fin l → Fin 2, ShellRound.entry u w s.get b x ^ 2)
    (Finset.sum_le_sum fun b _ => ?_) (Finset.single_le_sum
      (f := fun z => ∑ b : Fin l → Fin 2, ShellRound.entry u w z b x ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ _))
  rw [angular_eq hu b hl,classicalPartial,← Mixed.derivs_axis,ShellRound.entry,
    ← List.map_ofFn,List.ofFn_get]
  exact le_rfl

theorem phase (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (hf : ∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)
    (hc : ∀ x : Ambient, ∀ w : Sphere, ‖Optical.Dx u w x - innerSL ℝ w.val‖ ≤ 1/4)
    (hb : ∀ x ∈ band, ∀ w : Sphere, ∀ j ∈ Icc 1 4, ∀ l ≤ 2,
      ShellRound.length (Bounds.deviation u) w j l x ≤ D*η) :
    Phase D η u := by
  refine Phase.of_frame hu hf (fun x w => (close u w x).trans_le (hc x w)) frame ?_
  intro x hx w a ha l hl
  exact (angular_le (hu.sub Inversion.flat_smooth_phase) w a hl x).trans
    (hb x hx w _ ha l hl)

end Curvature.Initial.ShellOuter
