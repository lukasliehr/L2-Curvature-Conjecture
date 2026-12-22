import Curvature.Initial.CartesianBuffer.Frame
import Curvature.Initial.CartesianBuffer.Constant

/-!
# Ordered derivative bounds through the outer cutoff sphere
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CartesianBuffer
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedAngular (Seed globalSize mixedSize mixed)
open ShellRound (entry component length)
open Sobolev (axis directional)
open CapArea (frame)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {M ε : ℝ} {V : Seed} {w : Sphere} {x : Ambient}

variable {j l : ℕ}

theorem locally_zero {f : Ambient → ℝ} (h : f =ᶠ[𝓝 x] fun _ => 0)
    (b : List Ambient) : directional b f x = 0 := by
  induction b generalizing x with
  | nil => exact h.self_of_nhds
  | cons v b ih =>
    have he : directional b f =ᶠ[𝓝 x] fun _ => 0 :=
      h.eventuallyEq_nhds.mono fun _ hy => ih hy
    change fderiv ℝ (directional b f) x v = _
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl

theorem exterior (h : ∀ y : Ambient, 3/2 ≤ ‖y‖ → ∀ w, V (y,w) = 0)
    (hx : 3/2 < ‖x‖) (w : Sphere) (j : ℕ) {l : ℕ} (hl : l ≤ 1) :
    length V w j l x = 0 := by
  have he (a : Fin l → Fin 2) : component V w a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    have hu := h y (le_of_lt hy)
    interval_cases l
    · exact (ShellRound.component_zero V w a y).trans (hu w)
    rw [ShellRound.component_one,show (fun z => V (y,z)) = fun _ => 0 from funext hu]
    change fderiv ℝ (fun _ : Ambient => (0:ℝ)) w.val _ = 0
    rw [fderiv_const_apply]; rfl
  have hb (b : Fin j → Fin 3) (a : Fin l → Fin 2) : entry V w b a x = 0 :=
    locally_zero (he a) _
  simp only [length,hb,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,Real.sqrt_zero]

theorem outside (h : ∀ y : Ambient, 3/2 ≤ ‖y‖ → ∀ w, V (y,w) = 0)
    (he : 0 ≤ ε) {H : ℕ → ℝ} (hH : ∀ j, 0 ≤ H j)
    (hb : ∀ x : Ambient, 11/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2 →
      ∀ w j l, l ≤ 2 → length V w j l x ≤ H j * ε)
    (hx : 9/8 ≤ ‖x‖) (w : Sphere) (j : ℕ) (hl : l ≤ 1) :
    length V w j l x ≤ H j * ε := by
  rcases le_or_gt ‖x‖ (3/2) with hu|hu
  · exact hb x ⟨le_trans (by norm_num : (11:ℝ)/16 ≤ 9/8) hx,hu⟩ w j l (hl.trans one_le_two)
  rw [exterior h hu w j hl]
  exact mul_nonneg (hH _) he

theorem differential (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ V)
    (h : globalSize V ≤ ENNReal.ofReal (M * ε)) (hM : 0 ≤ M) (he : 0 ≤ ε)
    {G : ℝ} {C H : ℕ → ℝ} (hG : 1 ≤ G) (hH : ∀ j, 0 ≤ H j) (h₁ : 3*M ≤ H 1)
    (w : Sphere) (x : Ambient) :
    ‖Optical.Dx V w x‖ ≤ K G C H * ε ∧
    length V w 1 0 x ≤ K G C H * ε ∧ length V w 1 1 x ≤ K G C H * ε := by
  have hc := (mul_le_mul_of_nonneg_right (h₁.trans (K_single hG hH C)) he)
  rw [mul_assoc] at hc
  have hv : ‖Optical.Dx V w x‖ₑ ≤ ENNReal.ofReal (M * ε) := le_self_add.trans (point h w x)
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM he)] at hv
  exact ⟨hv.trans ((le_mul_of_one_le_left (mul_nonneg hM he) (by norm_num : (1:ℝ) ≤ 3)).trans hc),
    (first_length (mul_nonneg hM he) hs h w x zero_le_one).trans hc,
    (first_length (mul_nonneg hM he) hs h w x le_rfl).trans hc⟩

end Curvature.Initial.CartesianBuffer
