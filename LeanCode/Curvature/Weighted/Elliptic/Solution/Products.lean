import Curvature.Weighted.Elliptic.Energy

/-!
# Weighted products in the energy form

Lemma 16.23. The weighted product of two energy functions is in
L² by pairing the first function divided by the weight with the
unweighted cubic product in L². This gives the square root of the
Hardy constant times the cube of the Sobolev constant.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (pair covectorLength)
open Hilbert
open Hilbert.ManifoldEnergy (covector tests)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {V f : M → ℝ}

def sourceSize (f : M → ℝ) := (eLpNorm (fun x => A.w x * f x) 2 A.μ).toReal

theorem sourceSize_nonneg (f : M → ℝ) : 0 ≤ A.sourceSize f := ENNReal.toReal_nonneg

theorem product_pair {U W : M → ℝ} (hu : MemLp U 2 A.μ) (hw : MemLp W 2 A.μ) :
    Integrable (fun p => U p * W p) A.μ ∧
      (∫ p, |U p * W p| ∂A.μ) ≤ (eLpNorm U 2 A.μ).toReal * (eLpNorm W 2 A.μ).toReal := by
  obtain ⟨_,_,hi,_,he,hb⟩ := scalar_pairing
    (by simpa only [inv_one] using ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1)
    hu.coeFn_toLp.symm hw.coeFn_toLp.symm
  rw [Lp.norm_toLp,Lp.norm_toLp] at hb
  exact ⟨hi,he.trans_le hb⟩

theorem forcing_bound (hf : A.EnergySource f) (z : A.Energy) :
    Integrable (fun p => f p * z.value p) A.μ ∧
    (∫ p, |f p * z.value p| ∂A.μ) ≤ A.Hg * A.sourceSize f * ‖z‖ := by
  have he (p) : A.w p * f p * A.divWeight z.value p = f p * z.value p := by
    rw [CoreAtlas.divWeight,mul_right_comm,mul_div_cancel₀ _ (A.weight_ne p),mul_comm]
  obtain ⟨hm,hz⟩ := (A.energy_bounds z).2
  obtain ⟨hi,hb⟩ := A.product_pair hf hm
  simp_rw [he] at hi hb
  refine ⟨hi,hb.trans ((mul_le_mul_of_nonneg_left hz ENNReal.toReal_nonneg).trans_eq ?_)⟩
  unfold sourceSize
  ring

theorem forcing_integrable (hf : A.EnergySource f) (z : A.Energy) :
    Integrable (fun p => f p * z.value p) A.μ := (A.forcing_bound hf z).1

theorem cubic (b z : A.Energy) :
    MemLp (fun p => b.value p * (z.value p)^2) 2 A.μ ∧
    (eLpNorm (fun p => b.value p * (z.value p)^2) 2 A.μ).toReal ≤
      A.Sg^3 * ‖b‖ * ‖z‖^2 := by
  letI : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
  have h₁ : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₂ : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨y,hy,hy'⟩ := holder_smul_classes (r := 3) h₁.inv_add_inv_eq_inv z.value z.value
  obtain ⟨x,hx,hx'⟩ := holder_smul_classes (r := 2) h₂.inv_add_inv_eq_inv b.value y
  have he : ⇑x =ᵐ[A.μ] fun p => b.value p * (z.value p)^2 := by
    filter_upwards [hx,hy] with p hp hq
    rw [hp,hq,smul_eq_mul,smul_eq_mul,sq]
  refine ⟨(Lp.memLp x).ae_eq he,?_⟩
  rw [← eLpNorm_congr_ae he,← Lp.norm_def]
  have hs := A.Sg_pos
  refine hx'.trans ((mul_le_mul b.sobolev (hy'.trans (mul_self_le_mul_self
    (norm_nonneg _) z.sobolev)) (norm_nonneg y) (by positivity)).trans_eq ?_)
  ring

theorem weighted_product (b z : A.Energy) :
    MemLp (A.divWeight (fun p => b.value p * z.value p)) 2 A.μ ∧
    (eLpNorm (A.divWeight (fun p => b.value p * z.value p)) 2 A.μ).toReal ≤
      √(A.Hg * A.Sg^3) * ‖b‖ * ‖z‖ := by
  let W := A.divWeight (fun p => b.value p * z.value p)
  let U := A.divWeight b.value
  let D := fun p => b.value p * (z.value p)^2
  obtain ⟨hu,hu'⟩ := (A.energy_bounds b).2
  obtain ⟨hd,hd'⟩ := A.cubic b z
  obtain ⟨hi,hb⟩ := A.product_pair hu hd
  have hp (p) : ‖W p‖^2 ≤ |U p * D p| := by
    have hw := A.w_one p
    have ha := zero_lt_one.trans_le hw
    rw [Real.norm_eq_abs,sq_abs]
    refine le_trans ?_ (le_abs_self _)
    change (b.value p * z.value p / A.w p)^2 ≤ b.value p / A.w p * (b.value p * z.value p ^ 2)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hw
      (mul_nonneg (sq_nonneg (b.value p)) (sq_nonneg (z.value p)))]
  have hm : AEStronglyMeasurable W A.μ :=
    ((Lp.memLp b.value).1.mul (Lp.memLp z.value).1).div₀
      A.w_smooth.continuous.aestronglyMeasurable
  have hw : MemLp W 2 A.μ := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine hi.abs.mono' (hm.norm.pow 2) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp p
  have hH := zero_lt_one.trans_le A.Hg_one
  have hS := A.Sg_pos
  refine ⟨hw,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [Green.Capacity.norm_two_sq hw,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact (integral_mono ((memLp_two_iff_integrable_sq_norm hm).mp hw) hi.abs hp).trans
    (hb.trans ((mul_le_mul hu' hd' ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)))

def potentialCost (V : M → ℝ) := √(A.Hg * A.Sg^3) * A.sourceSize V

theorem interaction_bound (hV : A.EnergySource V) (b z : A.Energy) :
    Integrable (fun p => V p * b.value p * z.value p) A.μ ∧
    (∫ p, |V p * b.value p * z.value p| ∂A.μ) ≤ A.potentialCost V * ‖b‖ * ‖z‖ := by
  obtain ⟨hm,hz⟩ := A.weighted_product b z
  obtain ⟨hi,hb⟩ := A.product_pair hV hm
  have he (p) : A.w p * V p * A.divWeight (fun p => b.value p * z.value p) p =
      V p * b.value p * z.value p := by
    rw [CoreAtlas.divWeight,mul_right_comm,mul_div_cancel₀ _ (A.weight_ne p)]
    ring
  simp_rw [he] at hi hb
  refine ⟨hi,hb.trans ((mul_le_mul_of_nonneg_left hz ENNReal.toReal_nonneg).trans_eq ?_)⟩
  unfold potentialCost sourceSize
  ring

theorem interaction_integrable (hV : A.Potential V) (b z : A.Energy) :
    Integrable (fun p => V p * b.value p * z.value p) A.μ :=
  (A.interaction_bound hV.weighted b z).1

end Curvature.Weighted.Elliptic.AtlasData
