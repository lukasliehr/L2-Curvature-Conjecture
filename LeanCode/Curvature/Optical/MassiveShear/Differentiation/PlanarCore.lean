import Curvature.Heat.Plane.Metric
import Curvature.Optical.MassiveShear.Differentiation.AreaCore

/-!
# The shifted block in Lebesgue spaces

For `st:a19-massive-shear:differentiation`. For a plane whose metric is comparable to the Euclidean
one and whose connection is bounded, the area and the covariant gradient may be replaced by the
Lebesgue measure and the coordinate derivatives. The constant depends only on these bounds.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Massive (Plane W₂ block₂ spin)
open Sharp (X)
open Sobolev (axis)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- A bound of measures by the factor `c ≥ 1` costs at most the factor `c` in `L²`. -/
theorem eLpNorm_cost {E : Type*} [NormedAddCommGroup E] {μ ν : Measure X} {c : ℝ} (hc : 1 ≤ c)
    (h : μ ≤ ENNReal.ofReal c • ν) (f : X → E) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c * eLpNorm f 2 ν := by
  refine (eLpNorm_mono_measure f h).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,smul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.mpr hc
  refine (ENNReal.rpow_le_rpow_of_exponent_le h₁ (?_ : (1 / (2:ℝ≥0∞)).toReal ≤ 1)).trans_eq
    (ENNReal.rpow_one _)
  rw [ENNReal.toReal_div]
  norm_num

/-- Comparability of the plane metric with the Euclidean metric. -/
structure Pinned (L : Plane) (c : ℝ) : Prop where
  one : 1 ≤ c
  range : ∀ y w, c⁻¹ * ‖w‖^2 ≤ L.g y w w ∧ L.g y w w ≤ c * ‖w‖^2

namespace Pinned

variable {L : Plane} {c : ℝ} (h : Pinned L c)
include h

theorem pos : 0 < c := one_pos.trans_le h.one

theorem density (y : X) : c⁻¹ ≤ L.J y ∧ L.J y ≤ c :=
  (Heat.Plane.Comparable.mk h.one L.g L.smooth (fun x => L.metric.symm x) h.range).density y

theorem volume_le : (volume : Measure X) ≤ ENNReal.ofReal c • L.area := by
  have hm : Measurable fun y => ENNReal.ofReal (L.J y) :=
    L.density_smooth.continuous.measurable.ennreal_ofReal
  rw [Plane.area,← withDensity_smul _ hm]
  nth_rw 1 [← withDensity_one (μ := (volume : Measure X))]
  refine withDensity_mono (.of_forall fun y => ?_)
  change (1:ℝ≥0∞) ≤ ENNReal.ofReal c * ENNReal.ofReal (L.J y)
  rw [← ENNReal.ofReal_mul h.pos.le]
  refine ENNReal.one_le_ofReal.mpr ?_
  rw [← mul_inv_cancel₀ h.pos.ne']
  exact mul_le_mul_of_nonneg_left (h.density y).1 h.pos.le

theorem area_le : L.area ≤ ENNReal.ofReal c • (volume : Measure X) := by
  rw [Plane.area,← withDensity_const]
  exact withDensity_mono (.of_forall fun y => ENNReal.ofReal_le_ofReal (h.density y).2)

/-- The components of the coordinate vectors in the frame. -/
theorem component (y : X) (i a : Fin 2) : |L.g y (axis i) (L.e y a)| ≤ c := by
  set l := L.g y (axis i) (L.e y a) with hl
  have h₁ : 0 ≤ L.g y (axis i - l • L.e y a) (axis i - l • L.e y a) :=
    (mul_nonneg (inv_nonneg.mpr h.pos.le) (sq_nonneg _)).trans (h.range y _).1
  have h₂ : L.g y (L.e y a) (axis i) = l := L.metric.symm y _ _
  have h₃ : L.g y (L.e y a) (L.e y a) = 1 := by rw [L.ortho,if_pos rfl]
  have h₄ : L.g y (axis i) (axis i) ≤ c := by
    refine (h.range y (axis i)).2.trans_eq ?_
    rw [Sobolev.axis,PiLp.norm_single,norm_one,one_pow,mul_one]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h₂,h₃,← hl] at h₁
  refine abs_le_of_sq_le_sq ?_ h.pos.le
  nlinarith [h.one]

/-- The coordinate derivatives in terms of the covariant gradient. -/
theorem partial_le {s : ℝ} (hs : ∀ y a, |spin L.coordinates y a| ≤ s) (φ : X → W₂) (y : X)
    (i : Fin 2) : ‖fderiv ℝ φ y (axis i)‖ ≤
      2 * c * (‖block₂.grad L φ y‖ + s * ‖block₂.S‖ * ‖φ y‖) := by
  have h₁ (a : Fin 2) : fderiv ℝ φ y (L.e y a) =
      block₂.grad L φ y a - spin L.coordinates y a • block₂.S (φ y) :=
    (add_sub_cancel_right _ _).symm
  have h₂ (a : Fin 2) : ‖fderiv ℝ φ y (L.e y a)‖ ≤
      ‖block₂.grad L φ y‖ + s * ‖block₂.S‖ * ‖φ y‖ := by
    rw [h₁]
    refine (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ a) ?_)
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (hs y a) (block₂.S.le_opNorm _) (norm_nonneg _) ((abs_nonneg _).trans (hs y a))
  have h₃ : fderiv ℝ φ y (axis i) =
      ∑ a, L.g y (axis i) (L.e y a) • fderiv ℝ φ y (L.e y a) := by
    conv_lhs => rw [Passage.expand L y (axis i)]
    simp only [map_sum,map_smul]
  have h₄ (a : Fin 2) : ‖L.g y (axis i) (L.e y a) • fderiv ℝ φ y (L.e y a)‖ ≤
      c * (‖block₂.grad L φ y‖ + s * ‖block₂.S‖ * ‖φ y‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.component y i a) (h₂ a) (norm_nonneg _) h.pos.le
  rw [h₃,Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ((add_le_add (h₄ 0) (h₄ 1)).trans_eq ?_)
  ring

end Pinned

/-- The a priori bound and the dense range of a shifted block on test functions, in Lebesgue measure
and with coordinate derivatives. -/
structure BlockCore {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (E : Massive.Block W) (L : Plane) (C : ℝ) :
    Prop where
  bound : ∀ φ : X → W, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    eLpNorm φ 2 volume + ∑ i, eLpNorm (fun y => fderiv ℝ φ y (axis i)) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (fun y => E.expr L φ y + Complex.I • φ y) 2 volume
  dense : ∀ g : X → W, MemLp g 2 volume → ∀ δ : ℝ, 0 < δ → ∃ φ : X → W, ContDiff ℝ ∞ φ ∧
    HasCompactSupport φ ∧
      eLpNorm (fun y => E.expr L φ y + Complex.I • φ y - g y) 2 volume ≤ ENNReal.ofReal δ

/-- The factor between the constants of the two estimates. -/
def planarCost (c s C : ℝ) : ℝ :=
  c * (C * c) + ∑ _i : Fin 2, 2 * c * (c * (C * c) + s * ‖block₂.S‖ * (c * (C * c)))

theorem planarCost_nonneg {c s C : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hC : 0 ≤ C) :
    0 ≤ planarCost c s C := by
  unfold planarCost
  positivity

/-- The estimate and the dense range in Lebesgue measure and coordinate derivatives. -/
theorem AreaCore.core {L : Plane} {C c s : ℝ} (h : AreaCore L C) (hC : 0 ≤ C) (hp : Pinned L c)
    (hs₀ : 0 ≤ s) (hs : ∀ y a, |spin L.coordinates y a| ≤ s) :
    BlockCore block₂ L (planarCost c s C) where
  bound φ hφ hφc := by
    have hc := hp.pos.le
    have hM : 0 ≤ c * (C * c) := mul_nonneg hc (mul_nonneg hC hc)
    have hS : 0 ≤ s * ‖block₂.S‖ := mul_nonneg hs₀ block₂.S.opNorm_nonneg
    change _ ≤ _ * eLpNorm (shifted L φ) 2 (volume : Measure X)
    set N := eLpNorm (shifted L φ) 2 (volume : Measure X) with hN
    have h₀ {E : Type} [NormedAddCommGroup E] (f : X → E) (hf : eLpNorm f 2 L.area ≤
        ENNReal.ofReal C * eLpNorm (shifted L φ) 2 L.area) :
        eLpNorm f 2 volume ≤ ENNReal.ofReal (c * (C * c)) * N := by
      refine (eLpNorm_cost hp.one hp.volume_le f).trans ?_
      rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hC,mul_assoc,mul_assoc]
      refine mul_le_mul' le_rfl (hf.trans (mul_le_mul' le_rfl ?_))
      exact eLpNorm_cost hp.one hp.area_le _
    obtain ⟨h₁,h₂⟩ := h.bound φ hφ hφc
    have h₃ := h₀ _ h₁
    have h₄ := h₀ _ h₂
    have hm₁ : AEStronglyMeasurable (fun y => ‖block₂.grad L φ y‖) (volume : Measure X) :=
      (block₂.grad_smooth _ hφ).continuous.norm.aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable (fun y => ‖φ y‖) (volume : Measure X) :=
      hφ.continuous.norm.aestronglyMeasurable
    have h₅ (i : Fin 2) : eLpNorm (fun y => fderiv ℝ φ y (axis i)) 2 volume ≤
        ENNReal.ofReal (2 * c * (c * (C * c) + s * ‖block₂.S‖ * (c * (C * c)))) * N := by
      refine (eLpNorm_mono_real (g := (2 * c) • ((fun y => ‖block₂.grad L φ y‖) +
        (s * ‖block₂.S‖) • fun y => ‖φ y‖)) fun y => hp.partial_le hs φ y i).trans ?_
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * c),mul_assoc]
      refine mul_le_mul' le_rfl ((eLpNorm_add_le hm₁ (hm₂.const_smul _) one_le_two).trans ?_)
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg hS,eLpNorm_norm,eLpNorm_norm,
        ENNReal.ofReal_add hM (mul_nonneg hS hM),add_mul,ENNReal.ofReal_mul hS,mul_assoc]
      exact add_le_add h₄ (mul_le_mul' le_rfl h₃)
    refine (add_le_add h₃ (Finset.sum_le_sum fun i _ => h₅ i)).trans_eq ?_
    rw [← Finset.sum_mul,← add_mul,planarCost,ENNReal.ofReal_add hM
      (Finset.sum_nonneg fun _ _ => by positivity),ENNReal.ofReal_sum_of_nonneg
      fun _ _ => by positivity]
  dense g hg δ hδ := by
    have h₁ : MemLp g 2 L.area := (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hp.area_le
    obtain ⟨φ,hφ,hc,hd⟩ := h.dense g h₁ (δ/c) (div_pos hδ hp.pos)
    refine ⟨φ,hφ,hc,?_⟩
    refine (eLpNorm_cost hp.one hp.volume_le _).trans ((mul_le_mul' le_rfl hd).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hp.pos.le,mul_div_cancel₀ _ hp.pos.ne']

end Curvature.Optical.MassiveShear
