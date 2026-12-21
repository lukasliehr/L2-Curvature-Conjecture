import Curvature.Graph.SmoothMap.Variation
import Curvature.Graph.SmoothMap.Substitution

/-!
# Quadratic error for the undifferentiated source

Keep a separate majorant for the time and slope covectors. The
variation of each coefficient is estimated in the full jet, while
the retained direction has the appropriate integrability.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}

theorem size_add {m n : X → ℝ} (hm : P.Mem β 2 m) (hn : P.Mem β 2 n) :
    P.Mem β 2 (m+n) ∧ P.size β 2 (m+n) ≤ P.size β 2 m + P.size β 2 n := by
  have he : P.weighted β (m+n) = P.weighted β m + P.weighted β n := by
    funext x
    simp only [Patch.weighted,Pi.add_apply,smul_add]
  refine ⟨⟨he.symm ▸ hm.1.add hn.1,hm.2.add hn.2⟩,?_⟩
  rw [Patch.size,he,Patch.size,Patch.size,add_add_add_comm]
  exact add_le_add (eLpNorm_add_le hm.1.1 hn.1.1 (by norm_num))
    (eLpNorm_add_le hm.2.1 hn.2.1 (by norm_num))

namespace Coefficients
variable {K : ℕ → ℝ} {a : X → Jet → Hess →L[ℝ] ℝ} {b : X → Jet → ℝ}
    (c : Coefficients P β V K a b) {j : Input P β E C} (hj : Admissible j U V R)

include c hj in
theorem lower_error {z h : E} (hz : z ∈ U) (hh : z+h ∈ U) :
    ∃ m : X → ℝ, P.Mem β 2 m ∧
      P.size β 2 m ≤ ENNReal.ofReal ((K 2*C + K 2*C) * ‖h‖) ∧
      ∀ x ∈ P.D, ‖b x (j.e (z+h) x) - b x (j.e z x) -
        fderiv ℝ (b x) (j.e z x) (j.e h x)‖ ≤ C * ‖h‖ * ‖m x‖ := by
  obtain ⟨m,hm,hm₀,hm'⟩ := (c.timeRow hj.openV j).estimate 1 h
  obtain ⟨n,hn,hn₀,hn'⟩ := (c.slopeRow hj.openV j).estimate 1 h
  have hk := mul_nonneg (zero_le_one.trans (c.one 2)) j.nonneg
  refine ⟨m+n,(size_add hm hn).1,(size_add hm hn).2.trans ?_,fun x hx => ?_⟩
  · rw [ENNReal.ofReal_mul (add_nonneg hk hk),ENNReal.ofReal_add hk hk,add_mul,ofReal_norm]
    exact add_le_add hm₀ hn₀
  have ha := hj.permitted z hz x hx
  have hc := hj.permitted (z+h) hh x hx
  have he : j.e (z+h) x - j.e z x = j.e h x := by
    rw [j.e_add _ _ hx,Pi.add_apply,add_sub_cancel_left]
  refine segment_increment (f := b x) hj.convexV ha hc (c.lower_diff hj.openV hx) ?_
  intro v hv hle
  rw [he] at hle ⊢
  have h₁ := variation_operator (f := (c.timeRow hj.openV j).b x)
    (h := j.height.val h x) hj.convexV ha hv
    (fun _ hw => ((c.timeRow hj.openV j).slice_smooth hx).contDiffAt (hj.openV.mem_nhds hw))
    (hm' x hx)
  have h₂ := variation_operator (f := (c.slopeRow hj.openV j).b x)
    (h := j.slope.val h x) hj.convexV ha hv
    (fun _ hw => ((c.slopeRow hj.openV j).slice_smooth hx).contDiffAt (hj.openV.mem_nhds hw))
    (hn' x hx)
  rw [jet_split,jet_split (fderiv ℝ (b x) (j.e z x)),add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul,mul_comm,Pi.add_apply]
  have hm₁ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hm' x hx _ ha)
  have hm₂ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hn' x hx _ ha)
  exact mul_le_mul (hle.trans (j.e_bound h _ hx)) (le_abs_self _)
    (add_nonneg hm₁ hm₂) (mul_nonneg j.nonneg (norm_nonneg _))

end Coefficients
end Curvature.Graph.SmoothMap
