import Curvature.Initial.ShellRound.Basic
import Curvature.Initial.SeedChart.Basic
import Curvature.Initial.SelectedAngular.Global

/-!
# Converting the mixed operator estimate to the full Cartesian and round array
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

theorem first (V : Seed) (w : Sphere) (x : Ambient) (b : Fin 1 → Fin 3) (a : Fin 0 → Fin 2) :
    entry V w b a x = Optical.Dx V w x (axis (b 0)) := by
  rw [entry,show component V w a = _ from funext (ShellRound.component_zero V w a)]
  simp only [List.ofFn_succ,List.ofFn_zero,Function.comp_apply,directional,Optical.Dx]

theorem mixed_entry (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ V)
    (w : Sphere) (x : Ambient) (b : Fin 1 → Fin 3) (a : Fin 1 → Fin 2) :
    entry V w b a x = mixed V w x (axis (b 0)) (frame w (a 0)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (frame w (a 0))
  have he : component V w a = L ∘ Optical.angular V w := by
    funext y
    rw [ShellRound.component_one]
    exact DFunLike.congr_fun (SeedChart.gradient_angular hs w y) (frame w (a 0))
  have hd := (SelectedRound.angular_smooth (hs (x,w))).differentiableAt (by simp)
  rw [entry,he]
  simp only [List.ofFn_succ,List.ofFn_zero,Function.comp_apply,directional,
    (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

theorem point (h : globalSize V ≤ ENNReal.ofReal M) (w : Sphere) (x : Ambient) :
    ‖Optical.Dx V w x‖ₑ + mixedSize V w x ≤ ENNReal.ofReal M :=
  by
    refine le_trans ?_ (le_add_self.trans h)
    exact le_iSup_of_le x (le_iSup_of_le w le_rfl)

theorem first_entry (hp : 0 ≤ M) (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ V)
    (h : globalSize V ≤ ENNReal.ofReal M) (w : Sphere) (x : Ambient) {l : ℕ} (hl : l ≤ 1)
    (b : Fin 1 → Fin 3) (a : Fin l → Fin 2) :
    |entry V w b a x| ≤ M := by
  have hh := point h w x
  interval_cases l
  · have hb : ‖Optical.Dx V w x‖ₑ ≤ ENNReal.ofReal M := le_self_add.trans hh
    rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hp] at hb
    rw [first,← Real.norm_eq_abs]
    exact ((Optical.Dx V w x).le_of_opNorm_le hb _).trans_eq
      (by rw [Sobolev.norm_axis,mul_one])
  rw [mixed_entry hs,← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff hp,ofReal_norm]
  have hm : mixedSize V w x ≤ ENNReal.ofReal M := le_add_self.trans hh
  refine le_trans ?_ hm
  refine le_iSup_of_le (axis (b 0)) ?_
  refine le_iSup_of_le (Sobolev.norm_axis (b 0)) ?_
  refine le_iSup_of_le (frame w (a 0)) ?_
  exact le_iSup_of_le ((frame w).norm_eq_one (a 0)) le_rfl

theorem first_length (hp : 0 ≤ M) (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ V)
    (h : globalSize V ≤ ENNReal.ofReal M) (w : Sphere) (x : Ambient) {l : ℕ} (hl : l ≤ 1) :
    length V w 1 l x ≤ 3 * M := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_trans (b := ∑ _ : Fin 1 → Fin 3, ∑ _ : Fin l → Fin 2, M^2)
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_) ?_⟩
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (first_entry hp hs h w x hl b a) 2
  interval_cases l <;>
    norm_num [Finset.sum_const,Finset.card_univ,Fintype.card_fun,nsmul_eq_mul] <;> nlinarith

end Curvature.Initial.CartesianBuffer
