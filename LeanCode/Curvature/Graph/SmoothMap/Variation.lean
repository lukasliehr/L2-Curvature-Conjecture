import Curvature.Graph.SmoothMap.Factors
import Curvature.Graph.SmoothMap.Taylor
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# The scalar first variation

Subtract an arbitrary constant slope along the segment. Taking
slope zero proves membership of the undifferentiated lower term.
Taking the derivative at the first endpoint gives the quadratic
estimate for the mixed norm.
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

theorem segment_increment {f : Jet → ℝ} {a b : Jet} {s M : ℝ} (hc : Convex ℝ V)
    (ha : a ∈ V) (hb : b ∈ V) (hf : ∀ v ∈ V, DifferentiableAt ℝ f v)
    (h : ∀ v ∈ V, ‖v-a‖ ≤ ‖b-a‖ → ‖fderiv ℝ f v (b-a) - s‖ ≤ M) :
    ‖f b - f a - s‖ ≤ M := by
  let c : ℝ → Jet := AffineMap.lineMap a b
  let g := fun t => f (c t) - t * s
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt g (fderiv ℝ f (c t) (b-a) - s) (Icc 0 1) t := by
    have hc' : HasDerivAt c (b-a) t := AffineMap.hasDerivAt_lineMap
    have h₁ := (hf _ (hc.lineMap_mem ha hb ht)).hasFDerivAt.comp_hasDerivAt t hc'
    have h₂ : HasDerivAt (fun t => t * s) s t := by simpa using (hasDerivAt_id' t).mul_const s
    exact (h₁.sub h₂).hasDerivWithinAt
  have hg (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖fderiv ℝ f (c t) (b-a) - s‖ ≤ M := by
    refine h _ (hc.lineMap_mem ha hb (Ico_subset_Icc_self ht)) ?_
    have he : c t - a = t • (b-a) := by
      rw [show c = AffineMap.lineMap a b from rfl,AffineMap.lineMap_apply_module]
      module
    rw [he,norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have he : g 1 - g 0 = f b - f a - s := by simp [g,c]; ring
  rw [← he]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01' hd hg

namespace Coefficients
variable {K : ℕ → ℝ} {a : X → Jet → Hess →L[ℝ] ℝ} {b : X → Jet → ℝ}
    (c : Coefficients P β V K a b) {j : Input P β E C} (hj : Admissible j U V R)

include c in
theorem lower_diff (ho : IsOpen V) {x : X} (hx : x ∈ P.D) (v) (hv : v ∈ V) :
    DifferentiableAt ℝ (b x) v := by
  have h : ContDiffOn ℝ ∞ (b x) V :=
    c.lower.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨hx,hy⟩
  exact (h.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp)

include c hj in
theorem lower_majorant (z : E) (hz : z ∈ U) :
    ∃ m : X → ℝ, P.Mem β 2 m ∧ ∀ x ∈ P.D, ‖b x (j.e z x)‖ ≤ 1 * ‖m x‖ := by
  obtain ⟨m,hm,_,hm'⟩ := (c.timeRow hj.openV j).estimate 0 z
  obtain ⟨n,hn,_,hn'⟩ := (c.slopeRow hj.openV j).estimate 0 z
  have hmn : P.Mem β 2 (m+n) := by
    have he : P.weighted β (m+n) = P.weighted β m + P.weighted β n := by
      funext x
      simp only [Patch.weighted,Pi.add_apply,smul_add]
    exact ⟨he.symm ▸ hm.1.add hn.1,hm.2.add hn.2⟩
  refine ⟨_,hmn,fun x hx => ?_⟩
  have h₀ : (0 : Jet) ∈ V := (j.e_zero hx) ▸ hj.permitted 0 hj.zero x hx
  have hg := hj.permitted z hz x hx
  have hrep := segment_increment (f := b x) (s := 0) (M := m x + n x)
    hj.convexV h₀ hg (c.lower_diff hj.openV hx)
  rw [c.zero x hx] at hrep
  simp only [sub_zero] at hrep
  rw [one_mul,Pi.add_apply]
  refine le_trans (hrep ?_) (le_abs_self _)
  intro v hv _
  rw [jet_split]
  have h₁ := hm' x hx v hv
  have h₂ := hn' x hx v hv
  rw [norm_iteratedFDeriv_zero] at h₁ h₂
  exact (norm_add_le _ _).trans (add_le_add
    ((((c.timeRow hj.openV j).b x v).le_opNorm _).trans h₁)
    ((((c.slopeRow hj.openV j).b x v).le_opNorm _).trans h₂))

end Coefficients
end Curvature.Graph.SmoothMap
