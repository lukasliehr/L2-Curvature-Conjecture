import Curvature.Sobolev.WeakDerivative
import Curvature.Wave.Normal.ConeFields
import Curvature.Wave.Normal.TestTools
import Mathlib.MeasureTheory.Function.Holder

/-!
# Slice fields representing zero and pairings near the base

Two steps of `st:fd160-1:cone-wave`. A continuous local `L²` slice field which represents the zero
distribution vanishes on all slices, caps included: the pairing with a spatial test is continuous
in time and is annihilated by all time tests. If the base slice of a field is zero, its pairings
with tests of size `C/ε` on `[ε,2ε]` tend to zero.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology
noncomputable section

namespace Curvature.Wave.Normal.ConeField

variable {d : ℕ} {l R c : ℝ} {x₀ : Eucl d} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (u : ConeField l R c x₀ V)

theorem ball_slice {b r : ℝ} (hc : 0 ≤ c) (hb : b ≤ l) (hr : r < R - c * b) {q : ℝ}
    (hq : q ∈ Icc 0 b) : closedBall x₀ r ⊆ coneSlice l R c x₀ q := by
  rw [coneSlice_eq ⟨hq.1,hq.2.trans hb⟩]
  refine closedBall_subset_ball (hr.trans_le ?_)
  have := mul_le_mul_of_nonneg_left hq.2 hc
  linarith

section Cylinder

variable {b r : ℝ} (hc : 0 ≤ c) (hb₀ : 0 < b) (hb : b ≤ l) (hr : r < R - c * b)
include hc hb₀ hb hr

omit [NormedSpace ℝ V] in
theorem memLp_cylinder {q : ℝ} (hq : q ∈ Icc 0 b) :
    MemLp (u.rep q) 2 (volume.restrict (ball x₀ r)) := by
  rw [u.rep_eq ⟨hq.1,hq.2.trans hb⟩]
  exact u.memLp_ball (a := ⟨0,le_rfl,hb₀.le.trans hb⟩) (b := ⟨b,hb₀.le,hb⟩)
    (fun q hq => ball_slice hc hb hr ⟨hq.1,hq.2⟩) (q := ⟨q,hq.1,hq.2.trans hb⟩) ⟨hq.1,hq.2⟩

omit [NormedSpace ℝ V] in
theorem tendsto_cylinder {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 b) :
    Tendsto (fun q => eLpNorm (u.rep q - u.rep q₀) 2 (volume.restrict (ball x₀ r)))
      (𝓝[Icc 0 b] q₀) (𝓝 0) := by
  have hl : ∀ {q}, q ∈ Icc 0 b → q ∈ Icc 0 l := fun hq => ⟨hq.1,hq.2.trans hb⟩
  have h := u.continuous_sq ⟨0,le_rfl,hb₀.le.trans hb⟩ ⟨b,hb₀.le,hb⟩ x₀ r
    (fun q hq => ball_slice hc hb hr ⟨hq.1,hq.2⟩) ⟨q₀,hl hq₀⟩ ⟨hq₀.1,hq₀.2⟩
  rw [tendsto_nhdsWithin_iff_subtype hq₀]
  let j : Icc 0 b → Icc 0 l := fun q => ⟨q,hl q.2⟩
  have hj : Tendsto j (𝓝 ⟨q₀,hq₀⟩)
      (𝓝[Icc (⟨0,le_rfl,hb₀.le.trans hb⟩ : Icc 0 l) ⟨b,hb₀.le,hb⟩] ⟨q₀,hl hq₀⟩) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun q => ⟨q.2.1,q.2.2⟩⟩
    exact (continuous_subtype_val.subtype_mk fun q => hl q.2).continuousAt
  refine (h.comp hj).congr fun q => ?_
  change eLpNorm (⇑(u.slice (j q)) - ⇑(u.slice ⟨q₀,hl hq₀⟩)) 2 _ = _
  rw [← u.rep_eq (hl q.2),← u.rep_eq (hl hq₀)]
  rfl

theorem continuous_test [CompleteSpace V] (g : 𝓓((⟨ball x₀ r,isOpen_ball⟩ : Opens (Eucl d)), ℝ)) :
    ContinuousOn (fun q => ∫ x in ball x₀ r, g x • u.rep q x) (Icc 0 b) := by
  have hg : MemLp g 2 (volume.restrict (ball x₀ r)) :=
    (g.contDiff.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).restrict _
  have hm {q} (hq : q ∈ Icc 0 b) := u.memLp_cylinder hc hb₀ hb hr hq
  refine continuousOn_iff_continuous_restrict.mpr (continuous_iff_continuousAt.mpr fun q₀ => ?_)
  have hL : Tendsto (fun q : Icc 0 b => (hm q.2).toLp) (𝓝 q₀) (𝓝 (hm q₀.2).toLp) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr ?_
    exact (tendsto_nhdsWithin_iff_subtype q₀.2 _ _).mp (u.tendsto_cylinder hc hb₀ hb hr q₀.2)
  have hp := (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).lpPairing
    (volume.restrict (ball x₀ r)) 2 2 hg.toLp).continuous.tendsto _).comp hL
  refine (hp.congr fun q => ?_).trans (le_of_eq (congrArg 𝓝 ?_)) <;>
  · simp only [Function.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp,(hm (Subtype.prop _)).coeFn_toLp] with x h₁ h₂
    rw [h₁,h₂]
    rfl

/-- The pairing with the product of a time test and a space test. -/
theorem test_zero [CompleteSpace V] (h : u.Represents 0)
    (g : 𝓓((⟨ball x₀ r,isOpen_ball⟩ : Opens (Eucl d)), ℝ)) {q : ℝ} (hq : q ∈ Icc 0 b) :
    ∫ x in ball x₀ r, g x • u.rep q x = 0 := by
  let J : Opens ℝ := ⟨Ioo 0 b,isOpen_Ioo⟩
  have hcont := u.continuous_test hc hb₀ hb hr g
  have hz : (fun q => ∫ x in ball x₀ r, g x • u.rep q x) =ᵐ[volume.restrict (J : Set ℝ)] 0 := by
    refine Sobolev.test_separation ((hcont.mono Ioo_subset_Icc_self).locallyIntegrableOn
      measurableSet_Ioo) fun φ => ?_
    have hsub : tsupport φ ×ˢ tsupport g ⊆ (coneInterior l R c x₀ : Set (Point d)) := by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      have ht' : t ∈ Ioo 0 b := φ.tsupport_subset ht
      have hx' : x ∈ ball x₀ r := g.tsupport_subset hx
      exact ⟨ball_slice hc hb hr (Ioo_subset_Icc_self ht') (ball_subset_closedBall hx'),
        ⟨ht'.1,ht'.2.trans_le hb⟩,mem_univ _⟩
    let ψ : 𝓓(coneInterior l R c x₀, ℝ) := mkTest _ (fun p => φ p.1 * g p.2)
      ((φ.contDiff.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)).contDiffOn
      (φ.hasCompactSupport.isCompact.prod g.hasCompactSupport.isCompact) hsub fun p _ hp => by
        rcases not_and_or.mp hp with hp | hp
        · rw [image_eq_zero_of_notMem_tsupport hp,zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hp,mul_zero]
    have hpair : ∀ q ∈ Ioo 0 l, u.pairing ψ q = φ q • ∫ x in ball x₀ r, g x • u.rep q x := by
      intro q hq
      have hψ : ∀ x ∈ coneSlice l R c x₀ q, ψ (q,x) = φ q * g x := fun x hx =>
        mkTest_apply ⟨hx,hq,mem_univ _⟩
      rw [pairing,setIntegral_congr_fun (coneSlice_open q).measurableSet
        fun x hx => congrArg (· • u.rep q x) (hψ x hx),← integral_smul]
      by_cases hqb : q < b
      · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (coneSlice_open q).measurableSet
          (ball_subset_closedBall.trans (ball_slice hc hb hr ⟨hq.1.le,hqb.le⟩)) fun x hx => ?_]
        · exact integral_congr_ae (.of_forall fun x => mul_smul _ _ _)
        · rw [test_off g hx.2,mul_zero,zero_smul]
      · have h₀ : φ q = 0 := test_off φ fun h => hqb h.2
        simp only [h₀,zero_mul,zero_smul,integral_zero]
    have hh := (h ψ).2
    rw [setIntegral_congr_fun measurableSet_Ioo hpair,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_right hb) fun q hq => ?_] at hh
    · exact hh.symm
    · rw [test_off φ hq.2,zero_smul]
  have he := Measure.eqOn_Icc_of_ae_eq volume hb₀.ne (g := fun _ => 0) (by
    rwa [← restrict_Ioo_eq_restrict_Icc]) hcont continuousOn_const
  exact he hq

end Cylinder

/-- A continuous local `L²` slice field representing the zero distribution is zero. -/
theorem slice_zero [CompleteSpace V] (hl : 0 < l) (hc : 0 < c) (h : u.Represents 0)
    (q : Icc 0 l) : u.slice q = 0 := by
  refine AEEqFun.ext (EventuallyEq.trans ?_ AEEqFun.coeFn_zero.symm)
  rw [← u.rep_eq q.2]
  have hU : coneSlice l R c x₀ q = ⋃ n : ℕ, ball x₀ (R - c * q - 1 / (n + 1)) := by
    rw [coneSlice_eq q.2]
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball.mp hx))
      exact ⟨n,mem_ball.mpr (by linarith)⟩
    · rintro ⟨n,hn⟩
      have : (0:ℝ) < 1 / (n + 1) := by positivity
      exact mem_ball.mpr (by linarith [mem_ball.mp hn])
  rw [hU]
  refine (ae_restrict_iUnion_iff _ _).mpr fun n => ?_
  set r := R - c * q - 1 / ((n:ℝ) + 1)
  have hn : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  obtain ⟨b,hqb,hb₀,hb,hr⟩ : ∃ b, (q:ℝ) ≤ b ∧ 0 < b ∧ b ≤ l ∧ r < R - c * b := by
    have hs : 0 < 1 / ((n:ℝ) + 1) / (2 * c) := by positivity
    refine ⟨min l (q + 1 / ((n:ℝ) + 1) / (2 * c)),le_min q.2.2 (by linarith),
      lt_min hl (by linarith [q.2.1]),min_le_left _ _,?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right l (q + 1 / ((n:ℝ) + 1) / (2 * c))) hc.le
    have h₂ : c * (q + 1 / ((n:ℝ) + 1) / (2 * c)) = c * q + 1 / ((n:ℝ) + 1) / 2 := by
      field_simp
    change R - c * q - 1 / ((n:ℝ) + 1) < _
    linarith
  have hq : (q:ℝ) ∈ Icc 0 b := ⟨q.2.1,hqb⟩
  have hm := u.memLp_cylinder hc.le hb₀ hb hr hq
  have hB : IsFiniteMeasure (volume.restrict (ball x₀ r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hi : IntegrableOn (u.rep q) (ball x₀ r) volume := hm.integrable one_le_two
  exact Sobolev.test_separation (Ω := ⟨ball x₀ r,isOpen_ball⟩) hi.locallyIntegrableOn
    fun g => u.test_zero hc.le hb₀ hb hr h g hq

/-- Pairings with tests of size `C/ε` on `[ε,2ε]` are small when the base slice is zero. -/
theorem small_slab (hl : 0 < l) (hc : 0 < c) {S : 𝓓'(coneInterior l R c x₀, V)}
    (h : u.Represents S) (h₀ : u.slice ⟨0,le_rfl,hl.le⟩ = 0) {δ C e : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (he : 0 < e) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ φ : 𝓓(coneInterior l R c x₀, ℝ),
      (∀ p, φ p ≠ 0 → p.1 ∈ Icc ε (2 * ε) ∧ ‖p.2 - x₀‖ ≤ R - δ) → (∀ p, |φ p| ≤ C / ε) →
        ‖S φ‖ ≤ e := by
  set b := min l (δ / (4 * c)) with hbd
  have hb₀ : 0 < b := lt_min hl (by positivity)
  have hb : b ≤ l := min_le_left _ _
  set r := R - δ / 2 with hrd
  have hr : r < R - c * b := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right l (δ / (4 * c))) hc.le
    have h₂ : c * (δ / (4 * c)) = δ / 4 := by field_simp
    linarith
  set B := volume.restrict (ball x₀ r)
  have hfin : B univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  set v := (B univ ^ (1/2:ℝ)).toReal
  have hv : B univ ^ (1/2:ℝ) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)).symm
  have hv₀ : 0 ≤ v := ENNReal.toReal_nonneg
  set e' := e / (C * v + 1)
  have he' : 0 < e' := by positivity
  have hz : u.rep 0 =ᵐ[B] 0 := by
    rw [u.rep_eq ⟨le_rfl,hl.le⟩,h₀]
    refine ae_mono (Measure.restrict_mono_set _ ?_) AEEqFun.coeFn_zero
    exact ball_subset_closedBall.trans (ball_slice hc.le hb hr ⟨le_rfl,hb₀.le⟩)
  have ht := u.tendsto_cylinder hc.le hb₀ hb hr (left_mem_Icc.mpr hb₀.le)
  have hev := ht.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr he'))
  obtain ⟨η,hη,hs⟩ := mem_nhdsWithin_iff.mp hev
  have hsmall : ∀ q ∈ Icc 0 b, q < η → eLpNorm (u.rep q) 2 B ≤ ENNReal.ofReal e' := by
    intro q hq hqη
    have hh : eLpNorm (u.rep q - u.rep 0) 2 B ≤ ENNReal.ofReal e' :=
      hs ⟨by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hq.1]; exact hqη,hq⟩
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) hh
    filter_upwards [hz] with x hx
    rw [Pi.sub_apply,hx,Pi.zero_apply,sub_zero]
  refine ⟨min b η / 2,by positivity,fun ε hε hε₀ φ hφ hφC => ?_⟩
  have hεb : 2 * ε < b := by linarith [min_le_left b η]
  have hεη : 2 * ε < η := by linarith [min_le_right b η]
  have hsub : Icc ε (2 * ε) ⊆ Ioo 0 l := fun q hq =>
    ⟨hε.trans_le hq.1,(hq.2.trans_lt hεb).trans_le hb⟩
  have hzero : ∀ q x, (q,x) ∉ Icc ε (2 * ε) ×ˢ closedBall x₀ (R - δ) → φ (q,x) = 0 := by
    intro q x hx
    by_contra hne
    exact hx ⟨(hφ _ hne).1,mem_closedBall_iff_norm.mpr (hφ _ hne).2⟩
  rw [(h φ).2,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun q hq => ?_]
  · have hbound : ∀ q ∈ Icc ε (2 * ε), ‖u.pairing φ q‖ ≤ e / ε := by
      intro q hq
      have hqb : q ∈ Icc 0 b := ⟨hε.le.trans hq.1,(hq.2.trans_lt hεb).le⟩
      have hm := u.memLp_cylinder hc.le hb₀ hb hr hqb
      have hpair : u.pairing φ q = ∫ x, φ (q,x) • u.rep q x ∂B := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (coneSlice_open q).measurableSet
          (ball_subset_closedBall.trans (ball_slice hc.le hb hr hqb)) fun x hx => ?_
        rw [hzero q x fun h => hx.2 (closedBall_subset_ball (by linarith) h.2),zero_smul]
      have h₁ : ‖u.pairing φ q‖ₑ ≤ ENNReal.ofReal (C / ε) *
          (ENNReal.ofReal e' * ENNReal.ofReal v) := by
        rw [hpair]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        calc ∫⁻ x, ‖φ (q,x) • u.rep q x‖ₑ ∂B ≤
            ∫⁻ x, ENNReal.ofReal (C / ε) * ‖u.rep q x‖ₑ ∂B := by
              refine lintegral_mono fun x => ?_
              rw [enorm_smul]
              gcongr
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hφC _)
          _ = ENNReal.ofReal (C / ε) * eLpNorm (u.rep q) 1 B := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,eLpNorm_one_eq_lintegral_enorm]
          _ ≤ _ := by
              gcongr
              refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hm.1).trans ?_
              rw [show (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal : ℝ) = 1/2 by norm_num,hv]
              gcongr
              exact hsmall q hqb (hq.2.trans_lt hεη)
      rw [← ENNReal.ofReal_mul he'.le,← ENNReal.ofReal_mul (by positivity),← ofReal_norm] at h₁
      refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₁).trans ?_
      have h₂ : C / ε * (e' * v) = e / ε * (C * v / (C * v + 1)) := by
        simp only [e']
        ring
      rw [h₂]
      refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
      linarith
    have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc ε (2 * ε))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hbound
    refine hn.trans (le_of_eq ?_)
    rw [Real.volume_real_Icc_of_le (by linarith)]
    field_simp
    ring
  · rw [pairing,setIntegral_congr_fun (coneSlice_open q).measurableSet
      (g := fun _ => (0 : V)) fun x _ => ?_,integral_zero]
    rw [hzero q x fun h => hq.2 h.1,zero_smul]

end Curvature.Wave.Normal.ConeField
