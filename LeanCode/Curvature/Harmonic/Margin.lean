import Curvature.Harmonic.Distance

/-!
# Curves and distance inside a coordinate buffer

`st:fd019-2:chart-distance`. The curve bound applies to each admissible
subdivision, including a cut in the middle of the last piece.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

open Atlas IsRiemannian
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p q : M} {χ : OpenPartialHomeomorph M X}
    {Q r a b : ℝ} (hg : IsRiemannian I g)

theorem piece_displacement (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q) (hc : Comparison g χ Q)
    {γ : ℝ → M} (hab : a < b) (hs : MapsTo γ (Icc a b) χ.source)
    (hd : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ENNReal.ofReal (‖χ (γ b) - χ (γ a)‖ / Real.sqrt Q) ≤ hg.elength γ a b := by
  let L : ℝ → ℝ := fun t => a + (b-a)*t
  have hp := sub_pos.mpr hab
  have hL : MapsTo L (Icc 0 1) (Icc a b) := fun t ht =>
    ⟨le_add_of_nonneg_right (mul_nonneg hp.le ht.1), by
      unfold L
      linarith [mul_le_of_le_one_right hp.le ht.2]⟩
  have hd' : ContDiff ℝ 1 L := by unfold L; fun_prop
  have he := coordinate_length hg hχ hq hc (hs.comp hL)
    (hd.comp hd'.contMDiff.contMDiffOn hL)
  have h₀ : L 0 = a := by simp [L]
  have h₁ : L 1 = b := by simp [L]
  have hlen : hg.elength (γ ∘ L) 0 1 = hg.elength γ a b := by
    rw [hg.elength_of_integrable (hg.integrableOn_speed zero_le_one
      (hd.comp hd'.contMDiff.contMDiffOn hL)), hg.elength_of_integrable
      (hg.integrableOn_speed hab.le hd)]
    refine congrArg ENNReal.ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hab.le]
    unfold L
    simp_rw [hg.speed_affine γ a hp]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => hg.speed γ (a+x)) hp.ne',
      intervalIntegral.integral_comp_add_left, mul_zero, mul_one, add_zero, add_sub_cancel,
      smul_eq_mul, mul_inv_cancel_left₀ hp.ne']
  rwa [hlen,Function.comp_apply,Function.comp_apply,h₀,h₁] at he

theorem prefix_displacement (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hc : Comparison g χ Q) (P : Admissible X p q) {t : ℝ}
    (ht : t ∈ Icc 0 1) (hS : MapsTo P.curve (Icc 0 t) χ.source) :
    ‖χ (P.curve t) - χ p‖ ≤ Real.sqrt Q * hg.length P := by
  have hu (i : ℕ) (hi : i ≤ P.n) : 0 ≤ P.cut i ∧
      ∀ s ∈ Icc 0 (min t (P.cut i)),
        ENNReal.ofReal (‖χ (P.curve s) - χ p‖ / Real.sqrt Q) ≤ hg.elength P.curve 0 s := by
    induction i with
    | zero =>
      rw [P.first]
      refine ⟨le_rfl,fun s hs => ?_⟩
      have hh := le_antisymm (hs.2.trans (min_le_right _ _)) hs.1
      simp [hh,P.start]
    | succ i ih =>
      have hcut := P.step i hi
      obtain ⟨h₀,h⟩ := ih (Nat.le_of_succ_le hi)
      refine ⟨h₀.trans hcut.le,fun s hs => ?_⟩
      obtain ⟨hst,hsi⟩ := le_min_iff.mp hs.2
      rcases le_or_gt s (P.cut i) with hle | hlt
      · exact h s ⟨hs.1,le_min hst hle⟩
      have hh := h (P.cut i) ⟨h₀,le_min (hlt.le.trans hst) le_rfl⟩
      have he := piece_displacement hg hχ hq hc hlt
        (hS.mono_left (Icc_subset_Icc h₀ hst)) ((P.smooth i hi).mono (Icc_subset_Icc le_rfl hsi))
      have ht' := norm_sub_le_norm_sub_add_norm_sub (χ (P.curve s)) (χ (P.curve (P.cut i))) (χ p)
      refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ht' (Real.sqrt_nonneg Q))).trans ?_
      rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), add_comm,
        ← hg.elength_add P.curve h₀ hlt.le]
      exact add_le_add hh he
  have he := (hu P.n le_rfl).2 t ⟨ht.1, by rw [P.last]; exact le_min le_rfl ht.2⟩
  have hl : hg.elength P.curve 0 t ≤ ENNReal.ofReal (hg.length P) := by
    rw [← hg.elength_eq_length, ← hg.elength_add P.curve ht.1 ht.2]
    exact le_self_add
  have hb := (ENNReal.ofReal_le_ofReal_iff (hg.length_nonneg P)).mp (he.trans hl)
  rwa [div_le_iff₀ (Real.sqrt_pos.mpr hq),mul_comm] at hb

theorem stays_inside [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hc : Comparison g χ Q) (hb : χ.target = ball 0 b) {y : X}
    (hy : y ∈ ball 0 b) {σ : ℝ} (hσ : σ ≤ b - ‖y‖)
    (P : Admissible X (χ.symm y) q) (hl : hg.length P < σ / Real.sqrt Q) :
    MapsTo P.curve (Icc 0 1) (χ.symm '' ball y σ) := by
  let R := Real.sqrt Q * hg.length P
  have hp := Real.sqrt_pos.mpr hq
  have hR : 0 ≤ R := mul_nonneg hp.le (hg.length_nonneg P)
  have hr : R < σ := by unfold R; rw [mul_comm]; exact (lt_div_iff₀ hp).mp hl
  have hu : Metric.closedBall y R ⊆ χ.target := by
    rw [hb]
    apply closedBall_subset_ball'
    rw [dist_zero_right]; linarith
  have hk := (isCompact_closedBall y R).image_of_continuousOn (χ.symm.continuousOn.mono hu)
  let S := P.curve ⁻¹' (χ.symm '' Metric.closedBall y R)
  have hs : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm]
    exact P.continuous.preimage_isClosed_of_isClosed isClosed_Icc hk.isClosed
  have h₀ : (0:ℝ) ∈ S := ⟨y,mem_closedBall_self hR,P.start.symm⟩
  have hx : MapsTo P.curve S χ.source := by
    rintro t ⟨v,hv,he⟩
    rw [← he]
    exact χ.map_target (hu hv)
  have hfull : Icc (0:ℝ) 1 ⊆ S := by
    apply hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
    intro t ht hleft
    have hc' := P.continuous t ⟨ht.1,ht.2.le⟩
    have hmem := hc'.preimage_mem_nhdsWithin
      (χ.open_source.mem_nhds (hx (hleft (right_mem_Icc.mpr ht.1))))
    obtain ⟨U,hU,hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
    obtain ⟨a,ha,ha'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mp
      (mem_nhdsWithin_of_mem_nhds hU)
    refine (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mpr ⟨a,ha,fun s hts => ?_⟩
    have hst : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hts.1.le,hts.2.le.trans ha.2⟩
    have hpath : MapsTo P.curve (Icc 0 s) χ.source := by
      intro v hv
      rcases le_or_gt v t with hv' | hv'
      · exact hx (hleft ⟨hv.1,hv'⟩)
      exact hU' ⟨ha' ⟨hv',hv.2.trans_lt hts.2⟩,hv.1,hv.2.trans hst.2⟩
    refine ⟨χ (P.curve s),?_,χ.left_inv (hpath (right_mem_Icc.mpr hst.1))⟩
    have hbound := prefix_displacement hg hχ hq hc P hst hpath
    rw [χ.right_inv (hb.symm ▸ hy : y ∈ χ.target)] at hbound
    rwa [mem_closedBall,dist_eq_norm]
  exact fun _ ht => image_mono (closedBall_subset_ball hr) (hfull ht)

theorem buffer_ball [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hc : Comparison g χ Q) (hb : χ.target = ball 0 b) {y : X}
    (hy : y ∈ ball 0 b) {σ : ℝ} (hσ : σ ≤ b - ‖y‖) :
    hg.spatialBall (χ.symm y) (σ / Real.sqrt Q) ⊆ χ.symm '' ball y σ := by
  intro z hz
  obtain ⟨P,hP⟩ := hg.exists_admissible_lt hz
  rw [← P.finish]
  exact stays_inside hg hχ hq hc hb hy hσ P
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hg.length_nonneg P)).mp hP)
    (right_mem_Icc.mpr zero_le_one)

theorem chart_buffer [T2Space M] (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q)
    (hc : Comparison g χ Q) (hb : χ.target = ball 0 b)
    {x y : X} (hx : x ∈ ball 0 (b/2)) (hy : y ∈ ball 0 (b/2)) :
    ENNReal.ofReal (‖x-y‖ / (2 * Real.sqrt Q)) ≤ hg.edist (χ.symm x) (χ.symm y) ∧
      hg.edist (χ.symm x) (χ.symm y) ≤ ENNReal.ofReal (Real.sqrt Q * ‖x-y‖) := by
  rw [mem_ball,dist_zero_right] at hx hy
  have hx' : x ∈ χ.target := by rw [hb,mem_ball,dist_zero_right]; linarith [norm_nonneg x]
  have hy' : y ∈ χ.target := by rw [hb,mem_ball,dist_zero_right]; linarith [norm_nonneg y]
  constructor
  · by_contra! h
    let σ := ‖x-y‖ / 2
    have hs : σ ≤ b - ‖x‖ := by unfold σ; linarith [norm_sub_le x y]
    rw [show ‖x - y‖ / (2 * Real.sqrt Q) = σ / Real.sqrt Q by unfold σ; ring] at h
    obtain ⟨z,hz,he⟩ := buffer_ball hg hχ hq hc hb (show x ∈ ball 0 b from hb ▸ hx') hs h
    have hz' : z ∈ χ.target := by
      rw [hb]
      exact ball_subset_ball' (show σ + dist x 0 ≤ b by rw [dist_zero_right]; linarith) hz
    have he' : z = y := χ.symm.injOn hz' hy' he
    rw [he',mem_ball,dist_eq_norm,norm_sub_rev] at hz
    unfold σ at hz
    linarith [norm_nonneg (x-y)]
  · have hh := upper_distance hg hχ hq hc (show ball 0 b ⊆ χ.target by rw [hb])
      (χ.map_target hx') (χ.map_target hy') (by rw [χ.right_inv hx',← hb]; exact hx')
      (by rw [χ.right_inv hy',← hb]; exact hy')
    rwa [χ.right_inv hx',χ.right_inv hy',norm_sub_rev] at hh

end Curvature.Harmonic
