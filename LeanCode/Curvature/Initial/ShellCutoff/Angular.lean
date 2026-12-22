import Curvature.Initial.ShellCutoff.Product
import Curvature.Initial.SelectedCutoff.Regularity

/-!
# The angular tensor of a spatially localized phase

A constant scalar factors out of every round derivative. At fixed
position the cutoff is exactly such a scalar, including at the
boundary of its support.
-/

open Filter Metric Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.ShellCutoff
open Parabolic.Graph (Field Ambient)
open Angular (Sphere)
open Strip (Uniform)
open StripSelection (Frame phase)
open CutoffData (R U)
open ShellRound (component entry length)
open SelectedAngular (Seed)
open Coercivity (jet jet_step)

set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

theorem jet_mul (f : Sphere → ℝ) (c : ℝ) (l : ℕ) :
    jet (c • f) l = c • jet f l := by
  have he : Coercivity.ext (c • f) = c • Coercivity.ext f := rfl
  induction l with
  | zero =>
    funext x
    simp only [jet,he,Pi.smul_apply,map_smul]
  | succ l ih =>
    cases l with
    | zero =>
      funext x
      simp only [jet,he,fderiv_const_smul_field,Pi.smul_apply,map_smul]
    | succ l =>
      funext x
      apply ContinuousMultilinearMap.ext
      intro v
      rw [jet_step,ih,fderiv_const_smul_field (𝕜 := ℝ) (f := jet f (l+1)) c]
      change _ = c * jet f (l+2) x v
      rw [jet_step,mul_sub,Finset.mul_sum]
      rfl

variable {ε D CL CG : ℝ} {g k : Field} (S : Uniform ε D CL CG g k) (B : Frame)
    (φ : CutoffData.Spatial) (w : Sphere) {j l : ℕ}

theorem component_mul (a : Fin l → Fin 2) (x : Ambient) :
    component (Bounds.deviation (U φ (phase S B))) w a x =
      φ.φ x * component (R (phase S B)) w a x := by
  have he : (fun z => Bounds.deviation (U φ (phase S B)) (x,z)) =
      φ.φ x • (fun z => R (phase S B) (x,z)) :=
    funext fun z => SelectedCutoff.deviation S B φ (x,z)
  rw [component,he,jet_mul]
  rfl

theorem array_eq (V : Seed) (w : Sphere) (b : Fin j → Fin 3) (a : Fin l → Fin 2)
    (x : Ambient) :
    array (List.ofFn b) (component V w (l := l)) x a = entry V w b a x := by
  change Sobolev.directional ((List.ofFn b).map Sobolev.axis) _ x = _
  rw [List.map_ofFn]
  rfl

theorem norm_sq (V : Seed) (w : Sphere) (b : Fin j → Fin 3) (l : ℕ) (x : Ambient) :
    ‖array (List.ofFn b) (component V w (l := l)) x‖^2 =
      ∑ a : Fin l → Fin 2, entry V w b a x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (array_eq V w b a x)

theorem norm_le (V : Seed) (w : Sphere) (k : Word) (l : ℕ) (x : Ambient) :
    ‖array k (component V w (l := l)) x‖ ≤ length V w k.length l x := by
  apply Real.le_sqrt_of_sq_le
  have hh := norm_sq V w k.get l x
  rw [List.ofFn_get] at hh
  rw [hh]
  exact Finset.single_le_sum (f := fun b => ∑ a : Fin l → Fin 2, entry V w b a x ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ _)

end Curvature.Initial.ShellCutoff
