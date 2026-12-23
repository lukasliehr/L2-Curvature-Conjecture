import Curvature.Coulomb.Restart.Bochner
import Curvature.Coulomb.Window.Linear
import Curvature.Coulomb.Window.ValueMaps
import Curvature.Hilbert.LevelBound
import Curvature.Hilbert.NFTensorBounds.Truncation

/-!
# Homogeneous supremum estimate

Lemma `st:coulomb-restart:sup-lemma`. Level decay for the positive part of a scalar
component of a test gives the pointwise bound with constant `4 C^{3/2}`. By completeness of
`C₀(Σ;V)` it passes to `X_g(V)`. The representative agrees with the class because an `L⁶`
convergent sequence has an almost everywhere convergent subsequence.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace ZeroAtInfty
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : BilinearField I M} {hg : IsRiemannian I g} {C : ℝ}

/-- The constant of the supremum estimate. -/
def supConstant (C : ℝ) : ℝ := 4 * C ^ (3/2:ℝ)

section Tests

/-- The truncation of a test at a positive level, by (S) and monotone limits. -/
theorem truncation_test (hS : IsSobolev hg C) (u : Tests M ℝ) {G : M → ℝ}
    (hd : ∀ x, length hg (differential u.val) x ≤ G x) {b : ℝ} (hb : 0 < b) :
    eLpNorm (fun x => max (u.val x - b) 0) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm ({q | b < u.val q}.indicator G) 2 (volumeMeasure hg) := by
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u.val := Tests.smooth u
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0 < ε j := by unfold ε; positivity
  let F (j : ℕ) : Tests M ℝ := ⟨Hilbert.smoothPositivePart b (ε j) ∘ u.val,
    (Hilbert.smoothPositivePart.smooth _ _).contMDiff.comp hu,
    (Tests.compact u).comp_left (Hilbert.smoothPositivePart.zero_of_le (he j) hb.le)⟩
  have ha (j x) := Hilbert.smoothPositivePart.bounds (he j) b (u.val x)
  have hl (x) : Tendsto (fun j => (F j).val x) atTop (𝓝 (max (u.val x - b) 0)) := by
    have hh := (tendsto_const_nhds (x := max (u.val x - b) 0)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun j => sub_le_comm.mp (ha j x).2.2) (fun j => (ha j x).2.1)
  have hz (w : M → ℝ) (x : M) : length hg (differential w) x = hg.differentialNorm w x := by
    refine (sq_eq_sq₀ (length_nonneg hg _ x) (hg.differentialNorm_nonneg w x)).mp ?_
    rw [length_differential_sq,Green.LogLapse.f_eq]
    rfl
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j => (Tests.smooth (F j)).continuous.aestronglyMeasurable) _ (.of_forall hl)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall fun j => ?_).frequently)
  refine ((isSobolev_iff hg hS.1).mp hS (F j)).trans (mul_le_mul_right ?_ _)
  refine eLpNorm_mono_real fun x => ?_
  rw [Real.norm_of_nonneg (length_nonneg hg _ x),hz]
  exact Hilbert.NFTensorBounds.truncation_diff hg hu (fun y => (hz _ y).symm.trans_le (hd y))
    (he j) x

/-- The scalar supremum bound, from the level decay. -/
theorem scalar_sup (hS : IsSobolev hg C) (u : Tests M ℝ) {G : M → ℝ}
    (hd : ∀ x, length hg (differential u.val) x ≤ G x)
    (h₂ : MemLp G 2 (volumeMeasure hg)) (h₆ : MemLp G 6 (volumeMeasure hg)) (x : M) :
    u.val x ≤ 4 * √((C * (eLpNorm G 6 (volumeMeasure hg)).toReal) *
      (C * (eLpNorm G 2 (volumeMeasure hg)).toReal)) := by
  let μ := volumeMeasure hg
  letI : μ.IsOpenPosMeasure := (hg.open_volume (EuclideanSpace.basisFun (Fin 3) ℝ)).2
  have hu : Continuous u.val := (Tests.smooth u).continuous
  have hm : MemLp u.val 6 μ := (test_mem hg u).value
  let z : M → ℝ := fun y => max (u.val y) 0
  have hz : Continuous z := hu.sup continuous_const
  have hzu (y : M) : ‖z y‖ ≤ ‖u.val y‖ := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hz₆ : MemLp z 6 μ := hm.mono hz.aestronglyMeasurable (.of_forall hzu)
  have hD : (eLpNorm z 6 μ).toReal ≤ C * (eLpNorm G 2 μ).toReal := by
    have h : eLpNorm z 6 μ ≤ ENNReal.ofReal C * eLpNorm G 2 μ :=
      (eLpNorm_mono hzu).trans (((isSobolev_iff hg hS.1).mp hS u).trans (mul_le_mul_right
        (eLpNorm_mono_real fun y => by
          rw [Real.norm_of_nonneg (length_nonneg hg _ y)]
          exact hd y) _))
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.2.ne) h
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS.1] at h'
  have ht (t : ℝ) (hp : 0 < t) : (eLpNorm (fun y => max (z y - t) 0) 6 μ).toReal ≤
      (C * (eLpNorm G 6 μ).toReal) * μ.real {y | t < z y} ^ (1/3:ℝ) := by
    have hs : {y | t < z y} = {y | t < u.val y} := by
      ext y
      simp only [mem_setOf_eq,z,lt_max_iff,not_lt_of_gt hp,or_false]
    have hf : (fun y => max (z y - t) 0) = fun y => max (u.val y - t) 0 := by
      funext y
      change max (max (u.val y) 0 - t) 0 = _
      rcases le_total 0 (u.val y) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h,max_eq_right (by linarith : (0:ℝ) - t ≤ 0),
          max_eq_right (by linarith : u.val y - t ≤ 0)]
    have hfin := (Hilbert.sixth_level hz.measurable hz₆ hp).1
    rw [hs] at hfin ⊢
    rw [hf]
    have h := (truncation_test hS u hd hp).trans (mul_le_mul_right
      (Hilbert.NFTensorBounds.restricted_two (measurableSet_lt measurable_const hu.measurable)
        h₆) _)
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top h₆.2.ne (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne)) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS.1,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
      ← mul_assoc] at h'
    exact h'
  exact (le_max_left _ _).trans ((Hilbert.level_bound hz (fun y => le_max_right _ _) hz₆
    (mul_nonneg hS.1 ENNReal.toReal_nonneg) (mul_nonneg hS.1 ENNReal.toReal_nonneg) hD ht).2 x)

/-- The pointwise estimate on tests with values in `V`. -/
theorem test_sup (hS : IsSobolev hg C) (φ : Tests M V) (x : M) :
    ‖φ.val x‖ ≤ supConstant C * size hg 2 (differential φ.val) ^ (1/2:ℝ) *
      size hg 2 (cov hg.toSmoothMetric (differential φ.val)) ^ (1/2:ℝ) := by
  have hC := hS.1
  have h₀ {i : ℕ} (U : Field M V i) : 0 ≤ size hg 2 U := ENNReal.toReal_nonneg
  rcases eq_or_ne (φ.val x) 0 with hx | hx
  · rw [hx,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hC _))
      (Real.rpow_nonneg (h₀ _) _)) (Real.rpow_nonneg (h₀ _) _)
  let a : V := ‖φ.val x‖⁻¹ • φ.val x
  have ha : ‖a‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let T : V →L[ℝ] ℝ := innerSL ℝ a
  let u : Tests M ℝ := ⟨T ∘ φ.val,T.contDiff.contMDiff.comp (Tests.smooth φ),
    (Tests.compact φ).comp_left (map_zero T)⟩
  let G := length hg (differential φ.val)
  have hd (y : M) : length hg (differential u.val) y ≤ G y := by
    change length hg (differential (T ∘ φ.val)) y ≤ _
    rw [differential_mapValues T (Tests.smooth φ)]
    refine (length_mapValues_le hg T _ y).trans (mul_le_of_le_one_left (length_nonneg hg _ y) ?_)
    rw [innerSL_apply_norm,ha]
  have hs := smooth_differential hg.toSmoothMetric (Tests.smooth φ)
  have hc : HasCompact (differential φ.val) :=
    ⟨tsupport φ.val,Tests.compact φ,fun y hy => Tests.compact_differential φ hy⟩
  have hm := test_mem hg φ
  have h₆ : MemLp G 6 (volumeMeasure hg) := by
    obtain ⟨L,hL,hz⟩ := hc
    exact (hs.mem hg hL hz 6).memLp
  have hb := scalar_sup hS u hd hm.differential.memLp h₆ x
  have hv : u.val x = ‖φ.val x‖ := by
    change ⟪a,φ.val x⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  rw [hv] at hb
  have hg₆ : (eLpNorm G 6 (volumeMeasure hg)).toReal ≤
      C * size hg 2 (cov hg.toSmoothMetric (differential φ.val)) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.hessian.finite.ne)
      (hs.sobolev_compact hg hS hc)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at h
  refine hb.trans ?_
  have hz := h₀ (differential φ.val)
  have hh := h₀ (cov hg.toSmoothMetric (differential φ.val))
  have he : supConstant C * size hg 2 (differential φ.val) ^ (1/2:ℝ) *
      size hg 2 (cov hg.toSmoothMetric (differential φ.val)) ^ (1/2:ℝ) =
        4 * √((C * (C * size hg 2 (cov hg.toSmoothMetric (differential φ.val)))) *
          (C * size hg 2 (differential φ.val))) := by
    have hc₃ : C ^ (3/2:ℝ) = √(C ^ 3) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hC]
      norm_num
    rw [supConstant,hc₃,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,mul_assoc (4:ℝ),mul_assoc (4:ℝ),
      ← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₆ hC) (mul_nonneg hC hz)

end Tests

section Limits

variable {i : ℕ} {U : Field M V i}

omit [T2Space M] in
/-- Fatou's lemma for the sixth power of the lengths along an `L²` limit. -/
theorem six_limit {W : ℕ → Field M V i} (hU : Mem hg 2 U) (hW : ∀ n, Mem hg 2 (W n))
    (ht : Tendsto (fun n => eLpNorm (length hg (U - W n)) 2 (volumeMeasure hg)) atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hb : ∀ n, eLpNorm (length hg (W n)) 6 (volumeMeasure hg) ≤ b n)
    (hl : Tendsto b atTop (𝓝 B)) : eLpNorm (length hg U) 6 (volumeMeasure hg) ≤ B := by
  have hd : Tendsto (fun n => eLpNorm (length hg (W n) - length hg U) 2 (volumeMeasure hg))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => eLpNorm_mono_real fun x => ?_
    have h₁ := length_add_le hg (W n) (U - W n) x
    have h₂ := length_add_le hg U (W n - U) x
    rw [add_sub_cancel] at h₁ h₂
    rw [length_sub_comm hg (W n) U] at h₂
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [h₁,h₂]
  obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hW n).memLp.1) hU.memLp.1 hd).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hW (ns k)).memLp.1) _ ha).trans ?_
  exact (liminf_le_liminf (.of_forall fun k => hb (ns k))).trans_eq
    (hl.comp hns.tendsto_atTop).liminf_eq

omit [T2Space M] in
/-- All exponents between two and six. -/
theorem interpolate_length (h₂ : Mem hg 2 U)
    (h₆ : eLpNorm (length hg U) 6 (volumeMeasure hg) < ⊤) {p : ℝ≥0∞} (hp : p ∈ Icc 2 6) :
    Mem hg p U ∧ size hg p U ≤ size hg 2 U + size hg 6 U := by
  have ht : p ≠ ⊤ := (hp.2.trans_lt (by simp)).ne
  have hr : p.toReal ∈ Icc (2:ℝ) 6 := by
    have h₁ := ENNReal.toReal_mono ht hp.1
    have h₂ := ENNReal.toReal_mono (by simp) hp.2
    simpa using And.intro h₁ h₂
  have h₀ : 0 < p.toReal := by linarith only [hr.1]
  let θ : ℝ := 3 / p.toReal - 1/2
  have hl : 1/6 ≤ 1/p.toReal := one_div_le_one_div_of_le h₀ hr.2
  have hu : 1/p.toReal ≤ 1/2 := one_div_le_one_div_of_le zero_lt_two hr.1
  have he : (3:ℝ) / p.toReal = 3 * (1 / p.toReal) := by ring
  obtain ⟨hm,hb⟩ := FiniteBochner.six_interpolation (θ := θ) hr
    (by simp only [θ,he]; ring) h₂.memLp ⟨h₂.memLp.1,h₆⟩
  rw [ENNReal.ofReal_toReal ht] at hm hb
  refine ⟨⟨h₂.borel,hm.2⟩,hb.trans ?_⟩
  have ht₀ : 0 ≤ θ := by simp only [θ,he]; linarith only [hl]
  have ht₁ : θ ≤ 1 := by simp only [θ,he]; linarith only [hu]
  have a₀ : 0 ≤ size hg 2 U := ENNReal.toReal_nonneg
  have b₀ : 0 ≤ size hg 6 U := ENNReal.toReal_nonneg
  refine (Real.geom_mean_le_arith_mean2_weighted ht₀ (sub_nonneg.mpr ht₁) a₀ b₀
    (add_sub_cancel _ _)).trans ?_
  exact add_le_add (mul_le_of_le_one_left a₀ ht₁)
    (mul_le_of_le_one_left b₀ (sub_le_self _ ht₀))

omit [T2Space M] in
/-- The norms between two and six in terms of the first-order norm. -/
theorem interpolate_sobolev {D : Field M V (i+1)} (hC : 0 ≤ C) (hU : Mem hg 2 U)
    (hD : Mem hg 2 D) (h : eLpNorm (length hg U) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg D) 2 (volumeMeasure hg))
    {p : ℝ≥0∞} (hp : p ∈ Icc 2 6) :
    Mem hg p U ∧ size hg p U ≤ (1+C) * (size hg 2 U + size hg 2 D) := by
  have hf := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hD.finite
  obtain ⟨hm,hb⟩ := interpolate_length hU (h.trans_lt hf) hp
  have h' := ENNReal.toReal_mono hf.ne h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at h'
  have a₀ : 0 ≤ size hg 2 U := ENNReal.toReal_nonneg
  have b₀ : 0 ≤ size hg 2 D := ENNReal.toReal_nonneg
  refine ⟨hm,hb.trans ?_⟩
  have := mul_nonneg hC a₀
  have h₆ : size hg 6 U ≤ C * size hg 2 D := h'
  nlinarith only [h₆,this,b₀]

/-- For smooth fields in `H¹_ext`. The derivative may be any weak one. -/
theorem smooth_interpolate [CompleteSpace V] (hS : IsSobolev hg C) (hs : IsSlice hg)
    {F : Field M V 1} {G : Field M V 2} (hF : Smooth F) (h : IsH1 hg F G)
    {p : ℝ≥0∞} (hp : p ∈ Icc 2 6) :
    Mem hg p F ∧ size hg p F ≤ (1+C) * normH1 hg F G := by
  have he := (hF.weak hg.toSmoothMetric).unique hg h.weak
  have hl : length hg (cov hg.toSmoothMetric F) =ᵐ[volumeMeasure hg] length hg G := by
    filter_upwards [he] with x hx
    simp only [length,Sequence.Bundle.length,hx]
  have hn := eLpNorm_congr_ae (p := 2) hl
  have h₆ := sobolev_field hS hs (.inl rfl) hF h.value.finite (hn.trans_lt h.derivative.finite)
  rw [hn] at h₆
  exact interpolate_sobolev hS.1 h.value h.derivative h₆ hp

variable {v : M → V} {w : Field M V 1} {h : Field M V 2}

/-- The Sobolev inequality for the differential of an element of `X_g(V)`. -/
theorem IsX.gradient_six (hS : IsSobolev hg C) (hv : IsX hg v w h) :
    eLpNorm (length hg w) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm (length hg h) 2 (volumeMeasure hg) := by
  obtain ⟨φ,hφ⟩ := hv.approx
  have hm (n : ℕ) := test_mem hg (φ n)
  have h₁ : Tendsto (fun n => eLpNorm (length hg (w - differential (φ n).val)) 2
      (volumeMeasure hg)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
      fun n => le_add_right le_add_self
  have h₂ : Tendsto (fun n => eLpNorm (length hg (h - cov hg.toSmoothMetric
      (differential (φ n).val))) 2 (volumeMeasure hg)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
      fun n => le_add_self
  have hx := size_tendsto one_le_two hv.hessian (fun n => (hm n).hessian)
    (fun n => hv.hessian.sub (hm n).hessian) h₂
  have hl : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (length hg (cov hg.toSmoothMetric
      (differential (φ n).val))) 2 (volumeMeasure hg)) atTop
        (𝓝 (ENNReal.ofReal C * eLpNorm (length hg h) 2 (volumeMeasure hg))) := by
    refine ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.ofReal_ne_top)
    refine ((ENNReal.tendsto_ofReal hx).congr fun n => ENNReal.ofReal_toReal
      (hm n).hessian.finite.ne).trans_eq ?_
    rw [size,ENNReal.ofReal_toReal hv.hessian.finite.ne]
  exact six_limit hv.differential (fun n => (hm n).differential) h₁ (fun n =>
    (smooth_differential hg.toSmoothMetric (Tests.smooth (φ n))).sobolev_compact hg hS
      ⟨tsupport (φ n).val,Tests.compact (φ n),fun y hy => Tests.compact_differential _ hy⟩) hl

/-- The bounds of `‖dv‖_p` for `2 ≤ p ≤ 6`. -/
theorem IsX.gradient_bound (hS : IsSobolev hg C) (hv : IsX hg v w h) {p : ℝ≥0∞}
    (hp : p ∈ Icc 2 6) : Mem hg p w ∧ size hg p w ≤ (1+C) * normX hg w h :=
  interpolate_sobolev hS.1 hv.differential hv.hessian (hv.gradient_six hS) hp

/-- A test as an element of `C₀(Σ;V)`. -/
def testZero (φ : Tests M V) : C₀(M, V) where
  toFun := φ.val
  continuous_toFun := (Tests.smooth φ).continuous
  zero_at_infty' := (Tests.compact φ).is_zero_at_infty

theorem root_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1/2:ℝ) * b ^ (1/2:ℝ) ≤ a + b := by
  refine (Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num) ha hb
    (by norm_num)).trans ?_
  linarith only [ha,hb]

theorem supConstant_nonneg (hC : 0 ≤ C) : 0 ≤ supConstant C :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg hC _)

/-- **Lemma `st:coulomb-restart:sup-lemma`.** The unique continuous representative lies in
`C₀(Σ;V)` and satisfies both pointwise bounds. -/
theorem homogeneous_sup [CompleteSpace V] (hS : IsSobolev hg C) (hv : IsX hg v w h) :
    ∃ u : C₀(M, V), ⇑u =ᵐ[volumeMeasure hg] v ∧
      (∀ u' : M → V, Continuous u' → u' =ᵐ[volumeMeasure hg] v → u' = u) ∧
      (∀ x, ‖u x‖ ≤ supConstant C * size hg 2 w ^ (1/2:ℝ) * size hg 2 h ^ (1/2:ℝ)) ∧
      ∀ x, ‖u x‖ ≤ supConstant C * normX hg w h := by
  letI : (volumeMeasure hg).IsOpenPosMeasure :=
    (hg.open_volume (EuclideanSpace.basisFun (Fin 3) ℝ)).2
  have hK := supConstant_nonneg hS.1
  obtain ⟨φ,hφ⟩ := hv.approx
  have hm (n : ℕ) := test_mem hg (φ n)
  have h₁ : Tendsto (fun n => eLpNorm (length hg (w - differential (φ n).val)) 2
      (volumeMeasure hg)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
      fun n => le_add_right le_add_self
  have h₂ : Tendsto (fun n => eLpNorm (length hg (h - cov hg.toSmoothMetric
      (differential (φ n).val))) 2 (volumeMeasure hg)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
      fun n => le_add_self
  let e (n : ℕ) : ℝ := size hg 2 (w - differential (φ n).val) +
    size hg 2 (h - cov hg.toSmoothMetric (differential (φ n).val))
  have he : Tendsto e atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₂)
    simpa [e,size,Function.comp_def] using this
  have hdist (m n : ℕ) : dist (testZero (φ m)) (testZero (φ n)) ≤ supConstant C * (e m + e n) := by
    have hE : 0 ≤ supConstant C * (e m + e n) := mul_nonneg hK (by
      simp only [e,size]; positivity)
    rw [dist_eq_norm,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hE).mpr fun x => ?_
    refine (test_sup hS (φ m - φ n) x).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((root_mul_le ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg).trans ?_) hK
    have tri {i : ℕ} {T A B : Field M V i} (hT : Mem hg 2 T) (hA : Mem hg 2 A)
        (hB : Mem hg 2 B) : size hg 2 (A - B) ≤ size hg 2 (T - A) + size hg 2 (T - B) := by
      have h := length_triangle (hg := hg) (p := 2) (U := A - B) (W := T - B) one_le_two
        (hT.sub hB).memLp.1 ((hA.sub hB).sub (hT.sub hB)).memLp.1
      have hs : length hg (A - B - (T - B)) = length hg (T - A) := by
        funext y
        rw [sub_sub_sub_cancel_right]
        exact length_sub_comm hg A T y
      rw [hs] at h
      have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(hT.sub hB).finite.ne,(hT.sub hA).finite.ne⟩) h
      rw [ENNReal.toReal_add (hT.sub hB).finite.ne (hT.sub hA).finite.ne] at h'
      exact h'.trans_eq (add_comm _ _)
    have hd : differential (φ m - φ n).val =
        differential (φ m).val - differential (φ n).val :=
      differential_sub (Tests.smooth (φ m)) (Tests.smooth (φ n))
    have hc : cov hg.toSmoothMetric (differential (φ m - φ n).val) =
        cov hg.toSmoothMetric (differential (φ m).val) -
          cov hg.toSmoothMetric (differential (φ n).val) := by
      rw [hd]
      exact (smooth_differential hg.toSmoothMetric (Tests.smooth (φ m))).cov_sub _
        (smooth_differential hg.toSmoothMetric (Tests.smooth (φ n)))
    rw [hc,hd]
    have t₁ := tri hv.differential (hm m).differential (hm n).differential
    have t₂ := tri hv.hessian (hm m).hessian (hm n).hessian
    refine (add_le_add t₁ t₂).trans_eq ?_
    simp only [e]
    ring
  have hcauchy : CauchySeq fun n => testZero (φ n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hs : Tendsto (fun n => supConstant C * e n) atTop (𝓝 0) := by
      simpa using he.const_mul (supConstant C)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun m hm n hn => (hdist m n).trans_lt ?_⟩
    rw [mul_add]
    linarith only [hN m hm,hN n hn]
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx (x : M) : Tendsto (fun n => (φ n).val x) atTop (𝓝 (u x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hu))
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (testZero (φ n) - u).toBCF.norm_coe_le_norm x
  have hae : ⇑u =ᵐ[volumeMeasure hg] v := by
    have h₀ : Tendsto (fun n => eLpNorm ((φ n).val - v) 6 (volumeMeasure hg)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
        fun n => (eLpNorm_sub_comm _ _ _ _).trans_le (le_add_right le_self_add)
    obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => (hm n).value.1) hv.value.1 h₀).exists_seq_tendsto_ae
    filter_upwards [ha] with x hx'
    exact tendsto_nhds_unique ((hx x).comp hns.tendsto_atTop) hx'
  have hb (x : M) : ‖u x‖ ≤ supConstant C * size hg 2 w ^ (1/2:ℝ) * size hg 2 h ^ (1/2:ℝ) := by
    have hz := size_tendsto one_le_two hv.differential (fun n => (hm n).differential)
      (fun n => hv.differential.sub (hm n).differential) h₁
    have hh := size_tendsto one_le_two hv.hessian (fun n => (hm n).hessian)
      (fun n => hv.hessian.sub (hm n).hessian) h₂
    exact le_of_tendsto_of_tendsto' (hx x).norm
      (((hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/2))).const_mul (supConstant C)).mul
        (hh.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/2)))) fun n => test_sup hS (φ n) x
  refine ⟨u,hae,fun u' hc h' => ?_,hb,fun x => (hb x).trans ?_⟩
  · exact (hc.ae_eq_iff_eq _ u.continuous).mp (h'.trans hae.symm)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (root_mul_le ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) hK

end Limits

end Curvature.Coulomb
