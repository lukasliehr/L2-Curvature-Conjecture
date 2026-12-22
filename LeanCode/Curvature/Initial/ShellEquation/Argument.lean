import Curvature.Initial.ShellEquation.Partial

/-!
# Differentiating a coefficient on the angular graph

For a fixed event, the derivative of the coefficient argument
is the explicit rotation axis and the variation of the height
and slope. There is no displacement in the event variables.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellEquation
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip)
open Parabolic.Interior (Event D dt)
open Parabolic.Interior.Mixed (MatrixField principal drift)
open Local.Rotation (Index)
open Local (rotate)
open RotationCharts (Q)
open Strip (Uniform)
open Sobolev (axis directional)
open ShellAngular (family r v)
open OverlapCoefficients (Domain chartA chartF)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η d CL CG : ℝ} {g k : Field} {i : Index} {l : Plane} {x : Event}

open ShellComposition (dir J argument A F P variationA variationP)
abbrev Slots := List ShellComposition.Index
variable {j m : Fin 2} {u : Family} {h : Event → ℝ}

namespace Variation
variable (hU : Variation u h l j) (hx : x ∈ Ω)
include hU hx

theorem gradient_diff :
    DifferentiableAt ℝ (fun y => D (u y) x) l :=
  (differentiableAt_piLp 2).mpr fun a => (hU.gradient hx a).diff

theorem gradient_eq :
    fderiv ℝ (fun y => D (u y) x) l (axis j) = D h x := by
  apply PiLp.ext
  intro a
  let L := EuclideanSpace.proj (𝕜 := ℝ) a
  have he := (L.hasFDerivAt.comp l (hU.gradient_diff hx).hasFDerivAt).fderiv
  exact (DFunLike.congr_fun he.symm (axis j)).trans (hU.gradient hx a).eq

theorem argument_diff :
    DifferentiableAt ℝ (fun y => argument y (u y) x) l :=
  (differentiableAt_const x |>.prodMk ((hU.derivative hx).diff.prodMk
    (hU.gradient_diff hx))).prodMk differentiableAt_id

theorem argument_eq :
    fderiv ℝ (fun y => argument y (u y) x) l (axis j) =
      dir (.inr j) + ∑ o, J o h x • dir (.inl o) := by
  have hd := ((hasFDerivAt_const x l).prodMk ((hU.derivative hx).diff.hasFDerivAt.prodMk
    (hU.gradient_diff hx).hasFDerivAt)).prodMk (hasFDerivAt_id l)
  refine (DFunLike.congr_fun hd.fderiv (axis j)).trans ?_
  change ((0,fderiv ℝ (fun y => u y x) l (axis j),
    fderiv ℝ (fun y => D (u y) x) l (axis j)),axis j) = _
  rw [(hU.derivative hx).eq,hU.gradient_eq hx,Fintype.sum_option,Fin.sum_univ_two]
  have hh := Sobolev.sum_coord_axis (D h x)
  rw [Fin.sum_univ_two] at hh
  simp only [dir,J,SpatialRemainders.B,SpatialRemainders.P,Prod.smul_mk,Prod.mk_add_mk,
    smul_zero,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,hh]

theorem chain {f : Domain → ℝ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Λ)) (s : Slots) :
    Partial l j (fun y => directional (s.map dir) f (argument y (u y) x))
      (directional ((.inr j :: s).map dir) f (argument l (u l) x) +
        ∑ o, directional ((.inl o :: s).map dir) f (argument l (u l) x) * J o h x) := by
  have ho : IsOpen ((univ : Set SpatialRemainders.Source) ×ˢ Λ) := isOpen_univ.prod open_chart
  have hc := (ShellComposition.directional_smooth ho hf (s.map dir)).contDiffAt
    (ho.mem_nhds (show argument l (u l) x ∈ univ ×ˢ Λ from ⟨trivial,hU.inside⟩))
  have hd := ((hc.differentiableAt (by simp)).hasFDerivAt.comp l (f := fun y => argument y (u y) x)
    (hU.argument_diff hx).hasFDerivAt)
  refine ⟨hd.differentiableAt,(DFunLike.congr_fun hd.fderiv (axis j)).trans ?_⟩
  rw [ContinuousLinearMap.comp_apply,hU.argument_eq hx,map_add,map_sum]
  simp only [List.map_cons,directional,map_smul,smul_eq_mul,mul_comm]

theorem matrix (ha : ContDiffOn ℝ ∞ (chartA g i) (univ ×ˢ Λ))
    (s : Slots) (a b : Fin 2) :
    Partial l j (fun y => A g i y (u y) s a b x) (variationA g i l (u l) s j h a b x) :=
  hU.chain hx ((RicciCoordinates.coord a b).contDiff.comp_contDiffOn ha) s

theorem lower (hf : ContDiffOn ℝ ∞ (chartF g k i) (univ ×ˢ Λ)) (s : Slots) :
    Partial l j (fun y => F g k i y (u y) s x)
      (F g k i l (u l) (.inr j::s) x + ∑ o, F g k i l (u l) (.inl o::s) x * J o h x) :=
  hU.chain hx hf s

end Variation
end Curvature.Initial.ShellEquation
