import Curvature.Initial.ForcedStrip.LapseVariation.Source
import Curvature.Initial.ForcedStrip.Levels.Scalar

/-!
# Varying the leaf Laplacian on a fixed scalar germ

For `st:initial-angular:variations` and the operator terms of
`st:initial-angular:first-variation-lemma`, `st:initial-angular:second-lemma`,
work on the intersection of two open strip interiors. The frozen scalar
only needs to be smooth in the original one.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)
open Continuity (frame)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {f : Ambient → ℝ}

namespace Datum

variable (H : Datum T CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
include H hx

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "Dₓ" => fderivWithin ℝ

variable (hf : ContDiffOn ℝ ∞ f (F.inside w))
include hf

theorem frozen_split {z : Sphere} (hz : x ∈ F.inside z) :
    F.laplaceP g z f x = F.laplace g w f x -
      F.hessian g w f x (F.N g z x) (F.N g z x) -
      F.H g z x * Dₓ f (F.S w) x (F.N g z x) := by
  let U := F.inside w ∩ F.inside z
  have ho : IsOpen U := (F.open_inside w).inter (F.open_inside z)
  have hU : x ∈ U := ⟨hx,hz⟩
  let E := H.open_extension ho (show U ⊆ F.inside z from inter_subset_right)
  have hh : F.hessian g z f x = F.hessian g w f x := by
    have hg : F.gradScalar g z f =ᶠ[𝓝 x] F.gradScalar g w f := by
      filter_upwards [ho.mem_nhds hU] with y hy
      rw [Phase.gradScalar,Phase.gradScalar,fderivWithin_of_mem_nhds (F.strip_mem w hy.1),
        fderivWithin_of_mem_nhds (F.strip_mem z hy.2)]
    rw [Phase.hessian,Phase.hessian,Phase.vectorDCLM,Phase.vectorDCLM,
      fderivWithin_of_mem_nhds (F.strip_mem z hz),fderivWithin_of_mem_nhds (F.strip_mem w hx),
      hg.fderiv_eq (𝕜 := ℝ),hg.eq_of_nhds]
  have he := E.laplaceP_eq H.inverse (s := F.u (x,z)) ⟨x,hU,rfl⟩ hz.1
    (hf.mono (show U ⊆ F.inside w from inter_subset_left)).contMDiffOn
    (show EqOn f f (U ∩ F.S z) from fun _ _ => rfl)
  change F.laplaceP g z f x = F.laplace g z f x -
    F.hessian g z f x (F.N g z x) (F.N g z x) -
    F.H g z x * F.nScalar g z f x at he
  rw [he,F.nScalar_eq H.ambient.data.positive,Phase.laplace,Phase.laplace,
    Chart.metricTrace,Chart.metricTrace,hh,fderivWithin_of_mem_nhds (F.strip_mem w hx),
    fderivWithin_of_mem_nhds (F.strip_mem z hz)]

theorem hessian_symm_inside (X Y : Ambient) :
    F.hessian g w f x X Y = F.hessian g w f x Y X := by
  let E := H.open_extension (F.open_inside w) (Subset.refl (F.inside w))
  have he := E.hessian_eq hx hx.1 hf.contMDiffOn
    (show EqOn f f (F.inside w ∩ F.S w) from fun _ _ => rfl)
  rw [← he,← he,E.data.hessian_symmetric hf.contMDiffOn hx]

theorem frozen_laplace_jet :
    Jet (fun t => F.laplaceP g (d.arc t) f x) (F.laplaceP g w f x)
      (-2 * F.hessian g w f x (N x) (W x) - F.H₁ w g d x * F.nScalar g w f x -
        F.H g w x * Dₓ f (F.S w) x (W x))
      (-2 * F.hessian g w f x (W x) (W x) - 2 * F.hessian g w f x (N x) (Z x) -
        F.H₂ w g d x * F.nScalar g w f x - 2 * F.H₁ w g d x * Dₓ f (F.S w) x (W x) -
        F.H g w x * Dₓ f (F.S w) x (Z x)) := by
  have hn := H.normal_jet d hx
  have hq := hn.bilinear hn (F.hessian g w f x)
  rw [H.hessian_symm_inside hx hf (W x) (N x),H.hessian_symm_inside hx hf (Z x) (N x),
    smul_eq_mul] at hq
  have hh := ((Jet.const (F.laplace g w f x)).sub hq).sub
    ((H.mean_jet d hx).mul (hn.linear (Dₓ f (F.S w) x)))
  have ht := hh.germ (h := fun t => F.laplaceP g (d.arc t) f x)
    ((H.inverse.arc_inside d hx).mono fun _ hz => H.frozen_split hx hf hz)
  rw [← H.frozen_split hx hf hx,← F.nScalar_eq H.ambient.data.positive] at ht
  convert ht using 1 <;> ring

theorem fixed_C_jet :
    Jet (fun t => F.laplaceP g (d.arc t) f x) (F.laplaceP g w f x)
      (F.C w g d 1 f x) (F.C w g d 2 f x) := by
  have hj := H.frozen_laplace_jet d hx hf
  rw [Phase.C,Phase.C,hj.one,hj.two]
  exact hj

theorem frozen_operator_jet :
    Jet (fun t => F.L g (d.arc t) f x) (F.L g w f x)
      (Dₓ f (F.S w) x (W x) + ((a x)⁻¹)^2 * v x * F.laplaceP g w f x -
        (a x)⁻¹ * F.C w g d 1 f x)
      (Dₓ f (F.S w) x (Z x) + (((a x)⁻¹)^2 * b x - 2 * ((a x)⁻¹)^3 * (v x)^2) *
        F.laplaceP g w f x + 2 * ((a x)⁻¹)^2 * v x * F.C w g d 1 f x -
        (a x)⁻¹ * F.C w g d 2 f x) := by
  have hn := (H.normal_jet d hx).linear (Dₓ f (F.S w) x)
  have hd : Jet (fun t => F.nScalar g (d.arc t) f x) (F.nScalar g w f x)
      (Dₓ f (F.S w) x (W x)) (Dₓ f (F.S w) x (Z x)) := by
    rw [F.nScalar_eq H.ambient.data.positive w]
    refine hn.germ ?_
    filter_upwards [H.inverse.arc_inside d hx] with t ht
    rw [F.nScalar_eq H.ambient.data.positive,fderivWithin_of_mem_nhds (F.strip_mem w hx),
      fderivWithin_of_mem_nhds (F.strip_mem _ ht)]
  have hi := (H.lapse_jet d hx).inv (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  unfold Phase.L
  convert hd.sub (hi.mul (H.fixed_C_jet d hx hf)) using 1 <;> ring

end Datum
end Curvature.Initial.ForcedStrip
