import Curvature.Optical.Estimates.Cutoff
import Curvature.Optical.ShortNull.Sobolev.Strip

/-!
# The sixth power on a closed strip

Second half of the proof of Lemma `st:short-null:euclidean`. The least derivative lengths
`|∂_t a²|/(2a)` and `|∇_y a²|/(2a)` are measurable, so no regularity of the given lengths is
needed. A spatial cutoff `χ(y/m)` adds `(M/m)a` to the spatial length. The compact case and Fatou's
lemma give the estimate whenever `a` is square integrable.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.ShortNull.StripMagnitude
open Heat.Plane (X)

variable {t₀ t₁ : ℝ} {a d e : ℝ × X → ℝ}

local notation "μ₀" => Measure.restrict volume (Strip t₀ t₁)

/-- The least derivative lengths of `a` are measurable. -/
theorem exists_minimal (hlt : t₀ < t₁) (h : StripMagnitude t₀ t₁ a d e) :
    ∃ d₀ e₀ : ℝ × X → ℝ, StripMagnitude t₀ t₁ a d₀ e₀ ∧ (∀ z, 0 ≤ d₀ z) ∧ (∀ z, 0 ≤ e₀ z) ∧
      AEStronglyMeasurable d₀ μ₀ ∧ AEStronglyMeasurable e₀ μ₀ ∧
      eLpNorm d₀ 2 μ₀ ≤ eLpNorm d 2 μ₀ ∧ eLpNorm e₀ 2 μ₀ ≤ eLpNorm e 2 μ₀ := by
  let L := fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁)
  let R (z : ℝ × X) : X →L[ℝ] ℝ := (L z).comp (ContinuousLinearMap.inr ℝ ℝ X)
  have hu : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have hL : ContinuousOn L (Strip t₀ t₁) := h.smooth.continuousOn_fderivWithin hu le_rfl
  have hm : AEMeasurable (fun z => 2 * |a z|) μ₀ := h.measurable.norm.aemeasurable.const_mul 2
  have ht (z) (hz : z ∈ Strip t₀ t₁) : |L z (1,0)| ≤ |d z| * (2 * |a z|) := by
    refine (h.time z hz).trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2),mul_comm]
  have hs (z) (hz : z ∈ Strip t₀ t₁) : ‖R z‖ ≤ |e z| * (2 * |a z|) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (h.space z hz v).trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2),abs_norm]
    ring
  have hd {x r : ℝ} (z) (hz : z ∈ Strip t₀ t₁) (hx : x ≤ r * (2 * |a z|)) :
      x ≤ 2 * a z * (x / (2 * |a z|)) := by
    have ha := h.nonneg z hz
    rw [abs_of_nonneg ha] at hx ⊢
    rcases ha.eq_or_lt with h₀ | h₀
    · rw [← h₀] at hx ⊢
      linarith
    · rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun z => |L z (1,0)| / (2 * |a z|),fun z => ‖R z‖ / (2 * |a z|),
    ⟨h.nonneg,h.smooth,fun z hz => hd z hz (ht z hz),fun z hz v => ?_⟩,fun z => by positivity,
    fun z => by positivity,?_,?_,?_,?_⟩
  · calc
      _ ≤ ‖R z‖ * ‖v‖ := (R z).le_opNorm v
      _ ≤ 2 * a z * (‖R z‖ / (2 * |a z|)) * ‖v‖ := by
        gcongr
        exact hd z hz (hs z hz)
      _ = _ := by ring
  · exact (((hL.clm_apply continuousOn_const).abs.aestronglyMeasurable
      strip_measurable).aemeasurable.div hm).aestronglyMeasurable
  · exact (((hL.clm_comp continuousOn_const).norm.aestronglyMeasurable
      strip_measurable).aemeasurable.div hm).aestronglyMeasurable
  · refine eLpNorm_mono_ae (strip_ae.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (norm_nonneg _) (ht z hz)
  · refine eLpNorm_mono_ae (strip_ae.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (norm_nonneg _) (hs z hz)

/-- Multiplication by a spatial cutoff with derivative at most `c`. -/
theorem cut (h : StripMagnitude t₀ t₁ a d e) (hlt : t₀ < t₁) (hd : ∀ z, 0 ≤ d z)
    (he : ∀ z, 0 ≤ e z) {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (h₀ : ∀ y, 0 ≤ χ y)
    (h₁ : ∀ y, χ y ≤ 1) {c : ℝ} (hc : ∀ y, ‖fderiv ℝ χ y‖ ≤ c) :
    StripMagnitude t₀ t₁ (fun z => χ z.2 * a z) d (fun z => e z + c * a z) := by
  have hu : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have hs : (fun z => (χ z.2 * a z) ^ 2) = fun z => χ z.2 ^ 2 * a z ^ 2 :=
    funext fun z => mul_pow ..
  have hr (z) (hz : z ∈ Strip t₀ t₁) (u : ℝ × X) :
      fderivWithin ℝ (fun z => (χ z.2 * a z) ^ 2) (Strip t₀ t₁) z u =
        χ z.2 ^ 2 * fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁) z u +
          a z ^ 2 * (2 * χ z.2 * fderiv ℝ χ z.2 u.2) := by
    have hq := (h.smooth.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
    have hk := (((hχ.differentiable one_ne_zero z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := X))).pow 2).hasFDerivWithinAt (s := Strip t₀ t₁)
    rw [hs]
    refine (DFunLike.congr_fun ((hk.mul hq).fderivWithin (hu z hz)) u).trans ?_
    simp
  refine ⟨fun z hz => mul_nonneg (h₀ _) (h.nonneg z hz),?_,fun z hz => ?_,fun z hz v => ?_⟩
  · rw [hs]
    exact ((hχ.comp contDiff_snd).pow 2).contDiffOn.mul h.smooth
  · have ha := h.nonneg z hz
    have hz₀ := h₀ z.2
    rw [hr z hz,map_zero,mul_zero,mul_zero,add_zero,abs_mul,abs_of_nonneg (by positivity)]
    calc
      _ ≤ χ z.2 ^ 2 * (2 * a z * d z) := by gcongr; exact h.time z hz
      _ = χ z.2 * (2 * (χ z.2 * a z) * d z) := by ring
      _ ≤ 1 * (2 * (χ z.2 * a z) * d z) := by
        have := hd z
        gcongr
        exact h₁ _
      _ = _ := one_mul _
  · have ha := h.nonneg z hz
    have hz₀ := h₀ z.2
    have hv : |fderiv ℝ χ z.2 v| ≤ c * ‖v‖ := (fderiv ℝ χ z.2).le_of_opNorm_le (hc _) v
    rw [hr z hz]
    calc
      _ ≤ χ z.2 ^ 2 * |fderivWithin ℝ (fun z => a z ^ 2) (Strip t₀ t₁) z (0,v)| +
          a z ^ 2 * (2 * χ z.2 * |fderiv ℝ χ z.2 v|) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ χ z.2 ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ a z ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 2 * χ z.2)]
      _ ≤ χ z.2 ^ 2 * (2 * ‖v‖ * a z * e z) + a z ^ 2 * (2 * χ z.2 * (c * ‖v‖)) := by
        gcongr
        exact h.space z hz v
      _ = χ z.2 * (2 * ‖v‖ * (χ z.2 * a z) * e z) + 2 * ‖v‖ * (χ z.2 * a z) * (c * a z) := by ring
      _ ≤ 1 * (2 * ‖v‖ * (χ z.2 * a z) * e z) + 2 * ‖v‖ * (χ z.2 * a z) * (c * a z) := by
        have := he z
        gcongr
        exact h₁ _
      _ = _ := by ring

/-- The sixth power on a closed strip for a square integrable length. -/
theorem six (h : StripMagnitude t₀ t₁ a d e) (hlt : t₀ < t₁) (h₂ : eLpNorm a 2 μ₀ < ⊤) :
    eLpNorm a 6 μ₀ ≤ eLpNorm (fun y => a (t₀,y)) 4 volume +
      4 * (eLpNorm d 2 μ₀ + eLpNorm e 2 μ₀) := by
  obtain ⟨d₀,e₀,hm,hd,he,hdm,hem,hdl,hel⟩ := h.exists_minimal hlt
  obtain ⟨χ,hχ,-,-,hx,-,-,hb,hs⟩ := dilated_cutoff 2
  set M := ⨆ x, ‖fderiv ℝ χ x‖
  set A := eLpNorm (fun y => a (t₀,y)) 4 volume
  have hM : 0 ≤ M := Real.iSup_nonneg fun _ => norm_nonneg _
  let r (n : ℕ) : ℝ := (n:ℝ) + 1
  have hr (n : ℕ) : 0 < r n := by positivity
  let f (n : ℕ) (z : ℝ × X) : ℝ := χ ((r n)⁻¹ • z.2) * a z
  have hbound (n : ℕ) : eLpNorm (f n) 6 μ₀ ≤ A + 4 * (eLpNorm d 2 μ₀ +
      (eLpNorm e 2 μ₀ + ENNReal.ofReal (M / r n) * eLpNorm a 2 μ₀)) := by
    have hk := hm.cut hlt hd he (χ := fun y => χ ((r n)⁻¹ • y))
      ((hχ.of_le (by simp)).comp (contDiff_id.const_smul _)) (fun y => (hx _).1.1)
      (fun y => (hx _).1.2) (c := M / r n) (fun y => by
        rw [(hs _ (hr n)).1,norm_smul,norm_inv,Real.norm_of_nonneg (hr n).le,div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (le_ciSup hb _) (by have := hr n; positivity))
    refine (hk.compact_six hlt hdm (hem.add (h.measurable.const_mul _))
      (isCompact_closedBall (0:X) (2 * r n)) fun t _ y hy => ?_).trans ?_
    · have hn : 2 ≤ ‖(r n)⁻¹ • y‖ := by
        rw [norm_smul,norm_inv,Real.norm_of_nonneg (hr n).le,le_inv_mul_iff₀ (hr n),mul_comm]
        exact (not_le.mp fun hle => hy (mem_closedBall_zero_iff.mpr hle)).le
      change χ ((r n)⁻¹ • y) * a (t,y) = 0
      rw [(hx _).2.2 hn,zero_mul]
    · refine add_le_add (eLpNorm_mono fun y => ?_) (mul_le_mul_right (add_le_add hdl ?_) _)
      · rw [norm_mul,Real.norm_of_nonneg (hx _).1.1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hx _).1.2
      · refine (eLpNorm_add_le hem (h.measurable.const_mul _) one_le_two).trans
          (add_le_add hel ?_)
        rw [show (fun z => M / r n * a z) = (M / r n) • a from rfl,eLpNorm_const_smul,
          Real.enorm_of_nonneg (div_nonneg hM (hr n).le)]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (M / r n)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => M / r n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using ENNReal.tendsto_ofReal hz
  have hright : Tendsto (fun n : ℕ => A + 4 * (eLpNorm d 2 μ₀ +
      (eLpNorm e 2 μ₀ + ENNReal.ofReal (M / r n) * eLpNorm a 2 μ₀))) atTop
      (𝓝 (A + 4 * (eLpNorm d 2 μ₀ + eLpNorm e 2 μ₀))) := by
    have hq := (ENNReal.Tendsto.mul_const (b := eLpNorm a 2 μ₀) hlim (.inr h₂.ne)).const_add
      (eLpNorm e 2 μ₀)
    rw [zero_mul,add_zero] at hq
    exact (ENNReal.Tendsto.const_mul (hq.const_add _) (.inr (by finiteness))).const_add _
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) μ₀ :=
    ((hχ.continuous.comp (continuous_const_smul _)).comp
      continuous_snd).aestronglyMeasurable.mul h.measurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas a (.of_forall fun z => ?_)).trans
    ((liminf_le_liminf (.of_forall hbound)).trans hright.liminf_eq.le)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N,hN⟩ := exists_nat_ge ‖z.2‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : ‖(r n)⁻¹ • z.2‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (hr n).le,inv_mul_le_iff₀ (hr n),mul_one]
    exact hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  change a z = χ ((r n)⁻¹ • z.2) * a z
  rw [(hx _).2.1 hle,one_mul]

end Curvature.Optical.ShortNull.StripMagnitude
