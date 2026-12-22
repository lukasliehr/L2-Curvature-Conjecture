import Curvature.Initial.ShellCutoff.Angular
import Curvature.Initial.ShellCutoff.Cost
import Curvature.Initial.ShellRound.Smooth

/-!
# Cartesian and angular derivatives after the shell cutoff

Step 3 of `st:initial-cont:cartesian-buffer:derivatives`. The uncut
array estimates at a point pass to the cut phase at that same point.
The open ball used for differentiation contains both boundary spheres.
-/

open Filter Metric Set Manifold
open scoped ContDiff Real Topology Manifold
noncomputable section

namespace Curvature.Initial.ShellCutoff
open Parabolic.Graph (Field Ambient)
open Angular (Sphere)
open Strip (Uniform)
open StripSelection (Frame phase ball_subset s2)
open CutoffData (R U)
open ShellRound (component entry length)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {ε D CL CG : ℝ} {g k : Field} (S : Uniform ε D CL CG g k) (B : Frame)
    (φ : CutoffData.Spatial) (C : ℕ → ℝ) (he : 0 ≤ ε)
    {x : Ambient} {w : Sphere} {j l : ℕ}

local notation "G" => phase S B
local notation "T" => Bounds.deviation (U φ (phase S B))

theorem component_smooth (w : Sphere) (a : Fin l → Fin 2) (hl : l ≤ 2) :
    ContDiffOn ℝ ∞ (component (R G) w a) (ball 0 (7/4)) := by
  apply isOpen_ball.contDiffOn_iff.mpr
  intro y hy
  have hm : (y,w) ∈ (G).interiorSet := ball_subset S B w hy
  have hs := (s2 S B).smooth_joint.contMDiffAt ((s2 S B).open_interior.mem_nhds hm)
  exact ShellRound.smooth_component (hs.sub (Inversion.flat_smooth_phase (y,w))) a hl

include he

theorem row (hx : ‖x‖ < 7/4) (hl : l ≤ 2)
    (h : ∀ i ≤ j, length (R G) w i l x ≤ C i * ε) (b : Fin j → Fin 3) :
    ‖array (List.ofFn b) (component T w (l := l)) x‖ ≤
      2^j * (through (profile φ) j * (through C j * ε)) := by
  have heq : component T w (l := l) = fun a y => φ.φ y * component (R G) w a y :=
    funext fun a => funext (component_mul S B φ w a)
  rw [heq]
  have hv := mem_ball_zero_iff.mpr hx
  have hh := product isOpen_ball φ.smooth.contDiffOn
    (fun a => component_smooth S B w a hl) hv (List.ofFn b)
    (M := through (profile φ) j * (through C j * ε))
  rw [List.length_ofFn] at hh
  refine hh fun u v huv => ?_
  have hd := norm_le (R G) w v l x
  have hm := hd.trans ((h _ (by omega)).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (through_le (j := j) C (by omega))) he))
  exact mul_le_mul (profile_le φ u (by omega) x) hm (norm_nonneg _) (through_nonneg _ _)

theorem estimate (hx : 11/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2) (hl : l ≤ 2)
    (h : ∀ i ≤ j, length (R G) w i l x ≤ C i * ε) :
    length T w j l x ≤ cost φ C j * ε := by
  let M := 2^j * (through (profile φ) j * (through C j * ε))
  have hb (b : Fin j → Fin 3) : (∑ a : Fin l → Fin 2, entry T w b a x ^ 2) ≤ M^2 := by
    rw [← norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (row S B φ C he (by linarith only [hx.2]) hl h b) _
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (cost_nonneg ..) he,(Finset.sum_le_sum (fun b _ => hb b)).trans_eq ?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,cost]
  push_cast
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (3:ℝ)^j)]
  unfold M
  ring

end Curvature.Initial.ShellCutoff
