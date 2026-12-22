import Curvature.Initial.SmoothProfile.Result
import Curvature.Initial.PacketInput
import Curvature.Initial.LeafAmplitude
import Curvature.Initial.Differentiate

/-!
# Size of the differentiated profile on its own leaves
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.WordDerivatives
open Angular (Sphere Space)
open ScalarAssembly (rho)
open Inversion (Seed p q)
open Optical.NormalData (plus)
open PacketInput (Parameters Input Word)
open SmoothProfile (Sizes spatial)
open Bounds (Bounded)
open Differentiate (leading partialX)
open Sobolev (classicalGradient axis)

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {P : Parameters} {ε C : ℝ} (D : Input P ε) (W : Word)

def amplitude (z : Space × Sphere) : ℂ := W.amplitude D plus z

theorem leading_eq (j : Fin 3) (z : Space × Sphere) :
    leading (p D.u plus) (amplitude D W) j z =
      amplitude D W z * (q D.u plus z j : ℂ) := by
  rw [Inversion.q_entry]
  rfl

theorem density : D.phase.densitySup plus ≤ ENNReal.ofReal ((2:ℝ)^(3/2:ℝ) * (3/2)) := by
  refine iSup_le fun x => iSup_le fun w => ENNReal.ofReal_le_ofReal ?_
  have hd := (positive_matrix_bounds
    (Matrix.isHermitian_iff_isSymm.mp (D.graph.metric.positive x).isHermitian)
    (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) ≤ 2 by norm_num)
    (fun z => by rw [← Parabolic.Graph.form_dot]; exact D.graph.comparable x z)).2.1.1
  have hr : rho D.g x ≤ (2:ℝ)^(3/2:ℝ) := by
    refine (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < (1/2)^3))
      (Real.sqrt_le_sqrt hd)).trans_eq ?_
    rw [one_div,inv_pow,Real.sqrt_inv,inv_inv,Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hl := D.signed_lapse plus w x
  exact mul_le_mul hr hl.2 ((by norm_num : (0:ℝ) ≤ 1/2).trans hl.1) (by positivity)

variable {D W} (h : Sizes D W C)
include h

theorem smooth : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (amplitude D W) :=
  Complex.ofRealCLM.contDiff.contMDiff.comp h.smooth

theorem bounded : Bounded (amplitude D W) := by
  have hv := (W.size D.small).1
  have hp := D.small.1
  have hc := zero_lt_one.trans_le h.one
  refine ⟨(smooth h).continuous.measurable,C * W.V ε,mul_nonneg hc.le (hp.le.trans hv),?_⟩
  rintro ⟨x,w⟩
  rw [amplitude,Complex.norm_real]
  exact h.value x w

theorem partial_bounded (j : Fin 3) : Bounded (partialX j (amplitude D W)) := by
  have hc := (Differentiate.partial_smooth (smooth h) j).continuous
  have hk : IsCompact (closedBall (0:Space) (3/2) ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable,max 0 K,le_max_left _ _,?_⟩
  rintro ⟨x,w⟩
  by_cases hx : ‖x‖ ≤ 3/2
  · exact (hK (x,w) ⟨mem_closedBall_zero_iff.mpr hx,trivial⟩).trans (le_max_right _ _)
  have he : (fun y => amplitude D W (y,w)) =ᶠ[𝓝 x] fun _ => (W.background w : ℂ) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))).mono
      fun _ hy => congrArg Complex.ofReal (W.exterior D plus hy.le w)
  rw [partialX,he.fderiv_eq (𝕜 := ℝ)]
  simpa only [fderiv_const_apply,zero_apply,norm_zero] using
    (le_max_left (0:ℝ) K)

theorem leading_bounded (j : Fin 3) : Bounded (leading (p D.u plus) (amplitude D W) j) := by
  have hc := (Differentiate.leading_smooth (D.phase.signed plus).smooth (smooth h) j).continuous
  have hk : IsCompact (closedBall (0:Space) (3/2) ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB,hb⟩ := (bounded h).bound
  refine ⟨hc.measurable,max B K,hB.trans (le_max_left _ _),?_⟩
  rintro ⟨x,w⟩
  by_cases hx : ‖x‖ ≤ 3/2
  · exact (hK (x,w) ⟨mem_closedBall_zero_iff.mpr hx,trivial⟩).trans (le_max_right _ _)
  rw [leading_eq,D.prepared.q_exterior plus w (lt_of_not_ge hx).le,norm_mul,Complex.norm_real]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((PiLp.norm_apply_le w.val j).trans_eq (norm_eq_of_mem_sphere w))).trans
      ((hb _).trans (le_max_left _ _))

theorem component (j : Fin 3) (w : Sphere) (x : Space) :
    ‖partialX j (amplitude D W) (x,w)‖ ≤ ‖classicalGradient (spatial D W w) x‖ := by
  have hd := (Differentiate.slice h.smooth w).differentiable (by simp) x
  have he : partialX j (amplitude D W) (x,w) =
      ((classicalGradient (spatial D W w) x j : ℝ) : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv (axis j)
  rw [he,Complex.norm_real]
  exact PiLp.norm_apply_le _ _

theorem leaf (j : Fin 3) :
    D.phase.leafSup plus (partialX j (amplitude D W)) univ ≤ ENNReal.ofReal (C * ε) := by
  refine iSup_le fun w => iSup_le fun _ => ?_
  have hh (v : Seed) (hv : Bounds.Regular D.g v) (he : v = D.u) :
      hv.leafL2 w (partialX j (amplitude D W)) ≤ ENNReal.ofReal (C * ε) := by
    subst v
    refine iSup_le fun s => ?_
    refine le_trans ?_ ((le_iSup (fun t =>
      eLpNorm (fun x : D.geometry.level w t => classicalGradient (spatial D W w) x.val)
        2 (D.geometry.area w t)) s).trans (h.leaf w))
    rw [D.same_area]
    exact eLpNorm_mono fun x => component h j w x.val
  exact hh _ (D.phase.signed plus) (Optical.NormalData.signed_plus _)

end Curvature.Initial.WordDerivatives
