import Curvature.Optical.Negative.Incoming
import Curvature.Optical.Negative.ScreenFrame.Oriented

/-!
# Signed curvature and the screen star

Lemma 73.7 (`st:mainresultpres:retained-null:bianchi`). The orientation
in the projected area form and in the scalar dual curvature is the
same spacetime orientation. The first free index of the area form
is the free index of the star.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "Form" => Tensor.Field (ℝ × E) (I × M) 0 1

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def betaBar : Form :=
  f.screen.projectForm fun p => (oneFormEquiv _).symm
    ((1/2 : ℝ) • (a.smooth.flat p (f.B p)).comp
      (a.smooth.ricciEndomorphism p (f.B p) (f.L p)).toLinearMap)

theorem betaBar_apply (x : (f.screen.fibre p).plane) :
    oneFormEquiv _ (f.betaBar p) x.val = a.smooth.four p x.val (f.B p) (f.B p) (f.L p) / 2 := by
  rw [betaBar, f.screen.projectForm_one, LinearMap.comp_apply, Screen.proj_eq _ x.property,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    a.smooth.flat_apply, a.metric_symm, smul_eq_mul]
  change 1 / 2 * a.metric p (a.smooth.ricciEndomorphism p (f.B p) (f.L p) x.val) (f.B p) = _
  rw [a.smooth.ricciEndomorphism_pair]
  ring

theorem isForm_betaBar (b : Basis ι ℝ (ℝ × E)) : f.screen.IsForm b f.betaBar := by
  apply f.screen.isForm_project
  apply regular_of_values b f.isOpen
  intro W ho hw X hX
  let Y : Fin 4 → TangentField (ℝ × E) (I × M) := ![X 0,f.B,f.B,f.L]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact hX 0
    · exact f.phase.smooth_Lbar.mono hw
    · exact f.phase.smooth_Lbar.mono hw
    · exact f.phase.smooth_L.mono hw
  have H := smooth_value ho (regular_mono (a.smooth.smooth_curvatureTensor b) (subset_univ W)) hY
  refine ((contMDiffOn_const (c := (1/2:ℝ))).mul H).congr ?_
  intro p _
  letI := tangent_finite A p
  rw [value_one, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    a.smooth.flat_apply, a.metric_symm, smul_eq_mul, Pi.mul_apply, value, a.smooth.curvatureTensor_apply]
  exact congrArg ((1/2:ℝ) * ·)
    (a.smooth.ricciEndomorphism_pair (p := p) (X 0 p) (f.B p) (f.B p) (f.L p))

def sigmaField (p : I × M) := f.sigma p (o.fibre p)

def star (F : Form) : Form := f.screen.projectForm fun p =>
  letI := tangent_finite A p
  (oneFormEquiv _).symm ((f.volume o p).toMultilinearMap.toLinearMap
    ![a.T p,f.V p,0,f.screen.sharp F p] 2)

theorem star_apply (F : Form) (x : (f.screen.fibre p).plane) :
    oneFormEquiv _ (f.star o F p) x.val =
      f.volume o p ![a.T p,f.V p,x.val,f.screen.sharp F p] := by
  rw [star, f.screen.projectForm_one, LinearMap.comp_apply, Screen.proj_eq _ x.property,
    LinearEquiv.apply_symm_apply]
  exact congrArg (f.volume o p) (by funext i; fin_cases i <;> rfl)

theorem isForm_star {b : Basis ι ℝ (ℝ × E)} {F : Form} (hF : f.screen.IsForm b F) :
    f.screen.IsForm b (f.star o F) := by
  apply f.screen.isForm_project
  apply regular_of_values b f.isOpen
  intro W ho hw X hX
  let Y : Fin 4 → TangentField (ℝ × E) (I × M) := ![a.T,f.V,X 0,f.screen.sharp F]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact a.T_smooth.contMDiffOn
    · exact f.phase.smooth_N.mono hw
    · exact hX 0
    · exact (f.screen.isVector_sharp hF.1).1.mono hw
  refine (f.volume_smooth o ho hw hY).congr ?_
  intro p _
  letI := tangent_finite A p
  rw [value_one, LinearEquiv.apply_symm_apply]
  exact congrArg (f.volume o p) (by funext i; fin_cases i <;> rfl)

theorem star_sum (hp : p ∈ O) {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) (F : Form)
    (x : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    oneFormEquiv _ (f.star o F p) x.val =
      ∑ i, Contraction.area (f.screen.fibre p) (o.fibre p) x (e i) *
        oneFormEquiv _ (F p) (e i).val := by
  letI := tangent_finite A p
  let v : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem hp F⟩
  have h (i) : e.repr v i = oneFormEquiv _ (F p) (e i).val :=
    (he.coord v i).symm.trans (f.screen.sharp_pair F (e i))
  have hv : oneFormEquiv _ (f.star o F p) x.val =
      Contraction.area (f.screen.fibre p) (o.fibre p) x v := by
    rw [f.star_apply, Contraction.area_apply]
    rfl
  rw [hv, ← e.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_eq_mul, mul_comm]

def bianchiError : Form :=
  (f.d - f.tau) • f.betaBar + (2 : ℝ) • f.screen.dot f.chiBarHat f.beta -
    (fun p => 3 * f.rho p) • f.zetaBar + (fun p => 3 * f.sigmaField o p) • f.star o f.zetaBar

end Curvature.Optical.Negative
