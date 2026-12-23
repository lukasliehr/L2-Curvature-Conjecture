import Curvature.Optical.Section.Critical.Embeddings
import Curvature.Optical.ShortNull.Comparison
import Curvature.Optical.ShortNull.Sobolev.ChartComparison
import Curvature.ProductSlab.ArraySix

/-!
# The Sobolev inequality on a short null slab

Theorem `st:short-null:sobolev-thm`. The strip estimate in the global chart uses the fourth norm of
the initial value, which is at most `2C` times its intrinsic half norm since `C_{1/2} ≤ 2`. The
transfer of the bulk norms costs at most `C^{7/6}` in total. The norms are extended, so only the
square integrability of `f` has to be assumed. The weighted versions compare the two measures.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)
open Sobolev (S₃ classicalGradient)

/-- The planar embedding constant at order one half is `(16/π)^{1/4}`, which is at most two. -/
theorem half_constant : Sharp.PlaneSobolev.C (1/2) ≤ 2 := by
  have h₁ : (4 * Sharp.PlaneSobolev.p (1/2) / (Sharp.PlaneSobolev.p (1/2) - 2)) ^
      (1 / Sharp.PlaneSobolev.p (1/2)) ≤ 2 := by
    rw [Sharp.PlaneSobolev.four_exponent]
    calc
      _ ≤ (16:ℝ) ^ (1/4:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by
        rw [show (16:ℝ) = 2 ^ (4:ℝ) by norm_num,← Real.rpow_mul (by norm_num)]
        norm_num
  have h₂ : 2 * Sharp.PlaneSobolev.D (1/2) ≤ 1 := by
    have h : 1 ≤ √(Real.pi * (1 - 1/2)) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    unfold Sharp.PlaneSobolev.D
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    linarith
  have h₀ : 0 ≤ 2 * Sharp.PlaneSobolev.D (1/2) := by
    unfold Sharp.PlaneSobolev.D
    positivity
  calc
    _ ≤ (2:ℝ) * 1 := mul_le_mul h₁ (Real.rpow_le_one h₀ h₂ (by norm_num))
      (Real.rpow_nonneg h₀ _) (by norm_num)
    _ = 2 := mul_one 2

/-- `C_E = 2 + √2`. -/
def extensionConstant : ℝ := 2 + √2

/-- `C_* = C_E S₃ C^{7/6}`. -/
def slabConstant (C : ℝ) : ℝ := extensionConstant * S₃ * C ^ (7/6:ℝ)

theorem extension_bound : 4 ≤ extensionConstant * S₃ := by
  have h₃ : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₀ : 0 < √3 := Real.sqrt_pos.mpr three_pos
  have h₂ := Real.sqrt_nonneg 2
  rw [extensionConstant,S₃,← mul_div_assoc,le_div_iff₀ h₀]
  linarith

theorem slabConstant_le {C : ℝ} (hC : 0 ≤ C) : 4 * C ^ (7/6:ℝ) ≤ slabConstant C :=
  mul_le_mul_of_nonneg_right extension_bound (Real.rpow_nonneg hC _)

theorem slabConstant_pos {C : ℝ} (hC : 0 < C) : 0 < slabConstant C :=
  (mul_pos four_pos (Real.rpow_pos_of_pos hC _)).trans_le (slabConstant_le hC.le)

namespace Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {𝕜 : Type*} [RCLike 𝕜] {f : M → 𝕜}

local notation "D" => Strip t₀ t₁
local notation "μ₀" => Measure.restrict volume (Strip t₀ t₁)

/-- The initial section `P_{t₀}` with its surface chart. -/
def initial : SurfaceChart I g (S.cross t₀) C := S.chart (left_mem_Icc.mpr S.lt.le)

/-- The fourth norm of the initial value in the chart. An infinite half norm is allowed. -/
theorem initial_four (f : M → 𝕜) :
    eLpNorm (fun y => (f ∘ S.Ψ) (t₀,y)) 4 volume ≤ ENNReal.ofReal (2 * C) * S.initial.half f := by
  have hC := S.comparison_pos
  have hc := (S.initial.half_comparison f).2
  have he : f ∘ S.initial.map = fun y => (f ∘ S.Ψ) (t₀,y) := rfl
  rw [he] at hc
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  rcases eq_top_or_lt_top (flatHalf fun y => (f ∘ S.Ψ) (t₀,y)) with ht | ht
  · rw [ht,top_le_iff] at hc
    rw [hc,ENNReal.mul_top (by simp)]
    exact le_top
  · refine (Section.Critical.half_embedding ht).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal half_constant) hc

include S in
/-- A positive lower bound of the lapse on the slab is at most one. -/
theorem lapse_lower {m : ℝ} (h : ∀ p ∈ S.carrier, m ≤ lapse I g t p) : m ≤ 1 := by
  have hz : ((t₀,0) : ℝ × X) ∈ D := ⟨left_mem_Icc.mpr S.lt.le,trivial⟩
  exact (h _ (S.mem hz)).trans (S.lapse_mem hz).2

/-- A regular function is measurable for both measures of the slab. -/
theorem regular_measurable (hf : S.Regular f) :
    AEStronglyMeasurable (f ∘ S.Ψ) S.chartMeasure ∧ AEStronglyMeasurable (f ∘ S.Ψ) S.chartNull := by
  have h : AEStronglyMeasurable (f ∘ S.Ψ) μ₀ :=
    hf.continuousOn.aestronglyMeasurable StripMagnitude.strip_measurable
  exact ⟨h.mono_ac (withDensity_absolutelyContinuous _ _),
    h.mono_ac (withDensity_absolutelyContinuous _ _)⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The sixth norm on the slab with the coefficient `4C^{7/6}` and without the bulk term `‖f‖₂` on
the right. -/
theorem six_le (hf : S.Regular f) (h₂ : eLpNorm f 2 S.measure < ⊤) :
    eLpNorm f 6 S.measure ≤ ENNReal.ofReal (4 * C ^ (7/6:ℝ)) *
      (eLpNorm (S.sectionRate f) 2 S.measure + eLpNorm (S.nullRate f) 2 S.measure +
        S.initial.half f) := by
  have hC := S.comparison_pos
  obtain ⟨-,-,-,-,hL,ht,hy,h₆⟩ := S.chart_comparisons hf
  have hk := strip_scalar S.lt hf (hL.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂))
  have hr : C ^ (1/2:ℝ) ≤ C := by
    simpa using Real.rpow_le_rpow_of_exponent_le S.one_le (by norm_num : (1/2:ℝ) ≤ 1)
  have hc : ENNReal.ofReal (4 * C ^ (7/6:ℝ)) =
      ENNReal.ofReal (C ^ (1/6:ℝ)) * (4 * ENNReal.ofReal C) := by
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (7/6:ℝ) = 1/6 + 1 by norm_num,Real.rpow_add hC,Real.rpow_one]
    ring
  set T := eLpNorm (S.sectionRate f) 2 S.measure
  set L := eLpNorm (S.nullRate f) 2 S.measure
  set Q := S.initial.half f
  refine h₆.trans ?_
  rw [hc,mul_assoc]
  refine mul_le_mul_right ?_ _
  calc
    _ ≤ ENNReal.ofReal (2 * C) * Q +
        4 * (ENNReal.ofReal (C ^ (1/2:ℝ)) * L + ENNReal.ofReal C * T) :=
      hk.trans (add_le_add (S.initial_four f) (mul_le_mul_right (add_le_add ht hy) _))
    _ ≤ 4 * ENNReal.ofReal C * Q + 4 * (ENNReal.ofReal C * L + ENNReal.ofReal C * T) := by
      gcongr
      rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by ring

/-- The Sobolev inequality on a short null slab, with `C_* = C_E S₃ C^{7/6}`. -/
theorem sobolev (hf : S.Regular f) (h₂ : eLpNorm f 2 S.measure < ⊤) :
    eLpNorm f 6 S.measure ≤ ENNReal.ofReal (slabConstant C) *
      (eLpNorm (S.sectionRate f) 2 S.measure + eLpNorm (S.nullRate f) 2 S.measure +
        eLpNorm f 2 S.measure + S.initial.half f) := by
  refine (S.six_le hf h₂).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (slabConstant_le S.comparison_pos.le)) ?_)
  exact add_le_add_left le_self_add _

omit [SecondCountableTopology M] in
/-- The square norms for the two measures. -/
theorem two_weighted {G : Type*} [NormedAddCommGroup G] {m : ℝ} (hm : 0 < m)
    (h : ∀ p ∈ S.carrier, m ≤ lapse I g t p) (W : M → G) :
    eLpNorm W 2 S.measure ≤ ENNReal.ofReal (m ^ (-(1/2:ℝ))) * eLpNorm W 2 S.nullMeasure := by
  have hk := S.eLpNorm_le_null hm h W 2
  rwa [ENNReal.toReal_ofNat] at hk

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem collect {a x y z w x' y' z' : ℝ≥0∞} (ha : 1 ≤ a) (hx : x ≤ a * x')
    (hy : y ≤ a * y') (hz : z ≤ a * z') : x + y + z + w ≤ a * (x' + y' + z' + w) := by
  rw [mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add hx hy) hz) (le_mul_of_one_le_left' ha)

/-- The Sobolev inequality for the measure `ν_L`, when the lapse is bounded below. -/
theorem sobolev_weighted (hf : S.Regular f) {m : ℝ} (hm : 0 < m)
    (h : ∀ p ∈ S.carrier, m ≤ lapse I g t p) (h₂ : eLpNorm f 2 S.nullMeasure < ⊤) :
    eLpNorm f 6 S.nullMeasure ≤ ENNReal.ofReal (m ^ (-(1/2:ℝ)) * slabConstant C) *
      (eLpNorm (S.sectionRate f) 2 S.nullMeasure + eLpNorm (S.nullRate f) 2 S.nullMeasure +
        eLpNorm f 2 S.nullMeasure + S.initial.half f) := by
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (m ^ (-(1/2:ℝ))) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm (S.lapse_lower h)
      (by norm_num))
  have hk := S.sobolev hf ((S.two_weighted hm h f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂))
  refine (S.eLpNorm_null_le f 6).trans (hk.trans ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _),mul_comm (ENNReal.ofReal (m ^ _)),mul_assoc]
  exact mul_le_mul_right (collect h₁ (S.two_weighted hm h _) (S.two_weighted hm h _)
    (S.two_weighted hm h _)) _

end Slab

/-- Intermediate exponents for an almost everywhere measurable function. -/
theorem eLpNorm_between {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α}
    {f : α → G} (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≤ 6) :
    eLpNorm f p μ ≤ eLpNorm f 2 μ + eLpNorm f 6 μ := by
  have h := hf.norm.aemeasurable
  have he : (fun x => ‖f x‖) =ᵐ[μ] h.mk _ := h.ae_eq_mk
  have hk := ProductSlab.norm_between (μ := μ) (f := h.mk _) h.measurable_mk.norm hp hp'
  have hn (q : ℝ≥0∞) : eLpNorm (h.mk _) q μ = eLpNorm f q μ :=
    (eLpNorm_congr_ae he.symm).trans (eLpNorm_norm f)
  rw [hn,hn,hn] at hk
  exact hk.trans (max_le le_self_add le_add_self)

namespace Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {𝕜 : Type*} [RCLike 𝕜] {f : M → 𝕜}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The intermediate norms for both measures. The left side of the unweighted bound can also be
taken for `ν_L`. -/
theorem between (hf : S.Regular f) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≤ 6) :
    eLpNorm f p S.measure ≤ eLpNorm f 2 S.measure + eLpNorm f 6 S.measure ∧
      eLpNorm f p S.nullMeasure ≤ eLpNorm f 2 S.nullMeasure + eLpNorm f 6 S.nullMeasure ∧
      eLpNorm f p S.nullMeasure ≤ eLpNorm f 2 S.measure + eLpNorm f 6 S.measure := by
  have hm := S.regular_measurable hf
  have h₁ : eLpNorm f p S.measure ≤ eLpNorm f 2 S.measure + eLpNorm f 6 S.measure := by
    rw [(S.eLpNorm_chart f p).1,(S.eLpNorm_chart f 2).1,(S.eLpNorm_chart f 6).1]
    exact eLpNorm_between hm.1 hp hp'
  refine ⟨h₁,?_,(S.eLpNorm_null_le f p).trans h₁⟩
  rw [(S.eLpNorm_chart f p).2,(S.eLpNorm_chart f 2).2,(S.eLpNorm_chart f 6).2]
  exact eLpNorm_between hm.2 hp hp'

/-- The unweighted Sobolev inequality with its left side for `ν_L`. -/
theorem sobolev_left (hf : S.Regular f) (h₂ : eLpNorm f 2 S.measure < ⊤) :
    eLpNorm f 6 S.nullMeasure ≤ ENNReal.ofReal (slabConstant C) *
      (eLpNorm (S.sectionRate f) 2 S.measure + eLpNorm (S.nullRate f) 2 S.measure +
        eLpNorm f 2 S.measure + S.initial.half f) :=
  (S.eLpNorm_null_le f 6).trans (S.sobolev hf h₂)

end Slab
end Curvature.Optical.ShortNull
