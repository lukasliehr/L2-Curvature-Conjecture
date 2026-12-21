import Curvature.Graph.SmoothMap.Weights

/-!
# The three factors of the graph formula

A second derivative is paired with the leading coefficient. A
lower-order derivative is split into its time and slope components
before taking weighted estimates.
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

def timeMap : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ

def slopeMap : (Jet →L[ℝ] ℝ) →L[ℝ] Slope →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Slope Jet ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Slope)

theorem timeMap_bound : ‖timeMap‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le

theorem slopeMap_bound : ‖slopeMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  exact (f.opNorm_comp_le (ContinuousLinearMap.inr ℝ ℝ Slope)).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one _ _ _) (norm_nonneg _)).trans_eq
      (by rw [mul_one,one_mul]))

theorem jet_split (f : Jet →L[ℝ] ℝ) (v : Jet) :
    f v = timeMap (f (1,0)) v.1 + slopeMap f v.2 := by
  have he : v = v.1 • ((1,0) : Jet) + (0,v.2) := by ext <;> simp
  calc
    _ = f (v.1 • ((1,0) : Jet) + (0,v.2)) := congrArg f he
    _ = _ := by
      rw [map_add,map_smul,smul_eq_mul,mul_comm]
      rfl

theorem iterated_comp_le {v : Jet} {f : Jet → B} (hf : ContDiffAt ℝ ∞ f v)
    {L : B →L[ℝ] G} (hL : ‖L‖ ≤ 1) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (L ∘ f) v‖ ≤ ‖iteratedFDeriv ℝ n f v‖ := by
  rw [L.iteratedFDeriv_comp_left hf (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

namespace Coefficients
variable {K : ℕ → ℝ} {a : X → Jet → Hess →L[ℝ] ℝ} {b : X → Jet → ℝ}
    (c : Coefficients P β V K a b) (ho : IsOpen V) (j : Input P β E C)

include c ho in
theorem smooth_d :
    ContDiffOn ℝ ∞ (fun z : X × Jet => fderiv ℝ (b z.1) z.2) ((P.D : Set X) ×ˢ V) := by
  let H : (X × Jet) → Jet → ℝ := fun z v => b z.1 v
  intro z hz
  let T : (X × Jet) × Jet → X × Jet := fun y => (y.1.1,y.2)
  have hT : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry H) (z,z.2) :=
    (c.lower.comp hT.contDiffOn (mapsTo_preimage _ _ : MapsTo T (T ⁻¹' ((P.D : Set X) ×ˢ V)) _)).contDiffAt
      ((((P.D.isOpen.prod ho).preimage hT.continuous).mem_nhds hz))
  exact (hf.fderiv contDiffAt_snd (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))).contDiffWithinAt

def leadingRow (c : Coefficients P β V K a b) (j : Input P β E C) :
    Row P β V j.curvature ℝ (fun n => K n * C) where
  b := a
  smooth := c.leading
  nonneg n := mul_nonneg (zero_le_one.trans (c.one _)) j.nonneg
  estimate n h := by
    obtain ⟨m,hm,hb,h'⟩ := j.hessian_majorant (zero_le_one.trans (c.one n)) h
    exact ⟨m,hm,hb,fun x hx z hz =>
      (mul_le_mul_of_nonneg_right (c.leadingBound n x hx z hz) (norm_nonneg _)).trans (h' x hx)⟩

def timeRow (c : Coefficients P β V K a b) (ho : IsOpen V) (j : Input P β E C) :
    Row P β V j.height ℝ (fun n => K (n+1) * C) where
  b x := timeMap ∘ (fun z => fderiv ℝ (b x) z (1,0))
  smooth := timeMap.contDiff.comp_contDiffOn
    ((c.smooth_d ho).clm_apply contDiffOn_const)
  nonneg n := mul_nonneg (zero_le_one.trans (c.one _)) j.nonneg
  estimate n h := by
    obtain ⟨f,hf,hb,hb'⟩ := c.timeBound n
    obtain ⟨m,hm,ht,h'⟩ := j.height_majorant (zero_le_one.trans (c.one _)) h hf hb
    refine ⟨m,hm,ht,fun x hx z hz => ?_⟩
    have hs : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (b x) z (1,0)) V :=
      ((c.smooth_d ho).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy => ⟨hx,hy⟩)).clm_apply contDiffOn_const
    have hd := iterated_comp_le (hs.contDiffAt (ho.mem_nhds hz)) timeMap_bound n
    exact (mul_le_mul_of_nonneg_right (hd.trans (hb' x hx z hz)) (norm_nonneg _)).trans (h' x hx)

set_option maxHeartbeats 450000 in
def slopeRow (c : Coefficients P β V K a b) (ho : IsOpen V) (j : Input P β E C) :
    Row P β V j.slope ℝ (fun n => K (n+1) * C) where
  b x := slopeMap ∘ fderiv ℝ (b x)
  smooth := slopeMap.contDiff.comp_contDiffOn (c.smooth_d ho)
  nonneg n := mul_nonneg (zero_le_one.trans (c.one _)) j.nonneg
  estimate n h := by
    obtain ⟨f,hf,hb,hb'⟩ := c.slopeBound n
    obtain ⟨m,hm,ht,h'⟩ := j.slope_majorant (zero_le_one.trans (c.one _)) h hf hb
    refine ⟨m,hm,ht,fun x hx z hz => ?_⟩
    have hs : ContDiffOn ℝ ∞ (fderiv ℝ (b x)) V :=
      (c.smooth_d ho).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy => ⟨hx,hy⟩)
    have hd := iterated_comp_le (hs.contDiffAt (ho.mem_nhds hz)) slopeMap_bound n
    rw [norm_iteratedFDeriv_fderiv] at hd
    exact (mul_le_mul_of_nonneg_right (hd.trans (hb' x hx z hz)) (norm_nonneg _)).trans (h' x hx)

end Coefficients
end Curvature.Graph.SmoothMap
