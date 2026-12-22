import Curvature.Optical.Massive.FaceTraces.Hessian.Bulk
import Curvature.Optical.Massive.FaceTraces.Hessian.Single
import Curvature.Optical.Massive.Continuous.Operators

/-!
# Integrated first derivatives of the gradient of the inverse

In `st:fd110-1:face-traces`, apply the ordinary inverse on the
differentiated block to the sum of the gradient of the modified
input and the actual curvature product. The output is a strongly
measurable order-one representative of the prescribed pivot path
at almost every time.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open ContinuousInverse (Coefficients)
open Graph (Models)

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
    {C₀ h η s C : ℝ} (H : Face C₀ h η s E L) (hc : h + η ≤ (2*C₀)⁻¹)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem apply_two {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {A : Time s → Y →L[ℂ] Z}
    (hA : Strong A C) {u : Time s → Y} (hu : MemLp u 2 (intervalMeasure s)) :
    MemLp (fun t => A t (u t)) 2 (intervalMeasure s) ∧
      eLpNorm (fun t => A t (u t)) 2 (intervalMeasure s) ≤
        ENNReal.ofReal C * eLpNorm u 2 (intervalMeasure s) := by
  have he : ∀ᵐ t ∂intervalMeasure s, ‖A t (u t)‖ ≤ C * ‖u t‖ :=
    .of_forall fun t => hA.bound t _
  exact ⟨hu.of_le_mul (hA.aestronglyMeasurable hu.1) he,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2⟩

private theorem two_sum {Y : Type*} [NormedAddCommGroup Y]
    {u v : Time s → Y} (hu : MemLp u 2 (intervalMeasure s)) (hv : MemLp v 2 (intervalMeasure s))
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) {X Y' : ℝ≥0∞}
    (he : eLpNorm u 2 (intervalMeasure s) ≤ ENNReal.ofReal A * X)
    (hf : eLpNorm v 2 (intervalMeasure s) ≤ ENNReal.ofReal B * Y') :
    eLpNorm (u + v) 2 (intervalMeasure s) ≤ ENNReal.ofReal (A + B) * (X + Y') := by
  rw [ENNReal.ofReal_add ha hb,mul_add]
  exact (eLpNorm_add_le hu.1 hv.1 (by norm_num)).trans
    (add_le_add (he.trans (mul_le_mul_left le_self_add _)) (hf.trans (mul_le_mul_left le_add_self _)))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    {D : Block W}

def hessianCost (D : Block W) (C₀ C : ℝ) :=
  2 * (2*C + ‖Hessian.C D‖ * (2*C₀))

omit [CompleteSpace W] in
theorem hessianCost_one (D : Block W) (h₀ : 1 ≤ C₀) (hC : 1 ≤ C) :
    1 ≤ hessianCost D C₀ C := by
  unfold hessianCost
  linarith [show 0 ≤ ‖Hessian.C D‖ * (2*C₀) by positivity]

theorem hessian (hd : D.Clifford) (hC : 1 ≤ C)
    (M : ∀ t, Models D ((H.family hc).slice t) C)
    (N : ∀ t, Models D.extra ((H.family hc).slice t) C)
    {p : Time s → L2Class 2 W} (hp : Continuous p) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ t, eLpNorm (Hs.physical zero_le_one
      ((M t).plus.e.symm ((Hs.zeroEquiv 2 W).symm (p t)))) ⊤ volume ≤ ENNReal.ofReal B)
    (p₁ : Time s → Hs 1 2 W) (hm : MemLp p₁ 2 (intervalMeasure s))
    (he : ∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (p₁ t) = p t) :
    ∃ G : Time s → Hs 1 2 (Gradient 2 W), MemLp G 2 (intervalMeasure s) ∧
      (∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (G t) = (M t).R₀ (p t)) ∧
      eLpNorm G 2 (intervalMeasure s) ≤ ENNReal.ofReal (hessianCost D C₀ C) *
        (eLpNorm p₁ 2 (intervalMeasure s) + ENNReal.ofReal B) := by
  have hP := Coefficients.family (H.family hc)
  let u (t : Time s) := Hs.physical zero_le_one ((M t).plus.e.symm ((Hs.zeroEquiv 2 W).symm (p t)))
  have hu : Continuous u := (Hs.physical zero_le_one).continuous.comp
    ((ContinuousInverse.inverse hP le_rfl zero_le_one (fun t => (M t).plus)).joint.comp
      (continuous_id.prodMk ((Hs.zeroEquiv 2 W).symm.continuous.comp hp)))
  obtain ⟨k,hk,hke,hkn⟩ := bulk_curvature H hc (Hessian.C D) u hu hB hU
  let k₀ (t : Time s) := (Hs.zeroEquiv 2 (Gradient 2 W)).symm (k t)
  have hk₀ : MemLp k₀ 2 (intervalMeasure s) :=
    hk.of_le_mul (c := 1) ((Hs.zeroEquiv 2 (Gradient 2 W)).symm.continuous.comp_aestronglyMeasurable hk.1)
      (.of_forall fun t => by
        rw [one_mul]
        exact ((Hs.zeroEquiv 2 (Gradient 2 W)).symm.norm_map _).le)
  have hk₁ : eLpNorm k₀ 2 (intervalMeasure s) ≤
      ENNReal.ofReal (‖Hessian.C D‖ * (2*C₀)) * ENNReal.ofReal B :=
    (eLpNorm_mono (fun t => ((Hs.zeroEquiv 2 (Gradient 2 W)).symm.norm_map (k t)).le)).trans hkn
  let r (t : Time s) := (M t).gradient.out (p₁ t)
  obtain ⟨hr,hrn⟩ := apply_two
    (ContinuousInverse.gradient hP le_rfl zero_le_one (by linarith : 0 ≤ C)
      (fun t => (M t).gradient)) hm
  obtain ⟨hG,hGn⟩ := apply_two
    (ContinuousInverse.inverse hP le_rfl zero_le_one (fun t => (N t).plus))
      (show MemLp (r + k₀) 2 (intervalMeasure s) from hr.add hk₀)
  refine ⟨_,hG,?_,hGn.trans ?_⟩
  · filter_upwards [he,hke] with t ht ht'
    exact single_hessian hd (M t) (N t) (p t) (p₁ t) ht (k t) ht'
  · have h₀ := H.one
    rw [hessianCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    exact mul_le_mul_right (two_sum hr hk₀ (by positivity) (by positivity) hrn hk₁) _

end Curvature.Optical.Massive.FaceTraces
