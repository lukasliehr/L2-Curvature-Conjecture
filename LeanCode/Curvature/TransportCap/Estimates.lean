import Curvature.TransportCap.Bounds

/-!
# The four cap estimates on an abstract family of faces

Lemma `st:a17-transport-cap:coarea` for a measure `V` with faces `{u_ω = s}`. The numerical
constant is 64. Each estimate has one more factor `c_*` than the statement of the lemma. The
bulk estimate at `q = ∞` uses Tonelli's theorem for the angles at which the symbol exceeds its
essential bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Datum (radialConstant radialConstant_ge radialConstant_pos)

attribute [local irreducible] Datum.F

namespace Operator

variable {X W : Type*} [MeasurableSpace X] {A : Set X} [NormedAddCommGroup W]
    {o : Operator A} {a : ℤ} {k : ℕ} {H : X → Sphere → W}

/-- If `γ_ν = 0` the radial transform vanishes at almost every angle of positive weight. -/
theorem zero_mass (ha : a ∈ Icc (-2:ℤ) 1) (hγ : o.γ = 0) :
    ∀ᵐ ω ∂σ, o.η ω = 0 ∨ ∀ s, o.F a ω s = 0 := by
  have h := Datum.J_square (c := o.toDatum) ha
  have hm : Measurable fun ω => ENNReal.ofReal (o.η ω) * o.J a ω ^ 2 :=
    o.borel_η.ennreal_ofReal.mul ((o.J_borel a).pow_const 2)
  rw [hγ,zero_pow two_ne_zero,ENNReal.ofReal_zero,mul_zero,nonpos_iff_eq_zero,
    lintegral_eq_zero_iff hm] at h
  filter_upwards [h] with ω hω
  rcases mul_eq_zero.mp hω with h₁ | h₁
  · exact .inl (le_antisymm (ENNReal.ofReal_eq_zero.mp h₁) (o.mem_η ω).1)
  · refine .inr fun s => ?_
    have h₂ := o.F_sup a ω s
    rw [pow_eq_zero_iff two_ne_zero |>.mp h₁,mul_zero,nonpos_iff_eq_zero,enorm_eq_zero] at h₂
    exact h₂

/-- If `γ_ν = 0` the absolute cap vanishes at every point, for any symbol. -/
theorem absolute_zero (ha : a ∈ Icc (-2:ℤ) 1) (hγ : o.γ = 0) (x : X) :
    o.absolute a k H x = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae (zero_mass (o := o) ha hγ)] with ω hω
  rcases hω with h | h
  · rw [size,h,ENNReal.ofReal_zero,zero_mul,zero_mul,zero_mul]
  · rw [size,h,enorm_zero,mul_zero]

/-- If `γ_ν = 0` the signed cap vanishes at every point, for any symbol. -/
theorem signed_zero [NormedSpace ℂ W] (ha : a ∈ Icc (-2:ℤ) 1) (hγ : o.γ = 0) (x : X) :
    o.signed a k H x = 0 := by
  have h := signed_le (o := o) (a := a) (k := k) (H := H) x
  rw [absolute_zero ha hγ,nonpos_iff_eq_zero,enorm_eq_zero] at h
  exact h

/-- A symbol restricted to a set of base points. -/
def cut (Y : Set X) (H : X → Sphere → W) (x : X) (ω : Sphere) : W := Y.indicator (fun x => H x ω) x

/-- Multiplication by an indicator on the base commutes with the absolute cap. -/
theorem absolute_cut (Y : Set X) :
    o.absolute a k (cut Y H) = Y.indicator (o.absolute a k H) := by
  funext x
  by_cases hx : x ∈ Y
  · rw [indicator_of_mem hx]
    exact lintegral_congr fun ω => by rw [size,size,cut,indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    rw [size,cut,indicator_of_notMem hx,enorm_zero,mul_zero,zero_mul]

theorem signed_cut [NormedSpace ℂ W] (Y : Set X) :
    o.signed a k (cut Y H) = Y.indicator (o.signed a k H) := by
  funext x
  by_cases hx : x ∈ Y
  · rw [indicator_of_mem hx]
    exact integral_congr_ae (.of_forall fun ω => by
      simp only [integrand,cut,indicator_of_mem hx])
  · rw [indicator_of_notMem hx]
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans (integral_zero _ _)
    simp only [integrand,cut,indicator_of_notMem hx]
    rw [show power k (o.w x ω) (0:W) = 0 by
      rw [← norm_eq_zero,power_norm,norm_zero,mul_zero],smul_zero]

omit [MeasurableSpace X] in
theorem cut_le (Y : Set X) (x : X) (ω : Sphere) : ‖cut Y H x ω‖ₑ ≤ ‖H x ω‖ₑ := by
  by_cases hx : x ∈ Y
  · rw [cut,indicator_of_mem hx]
  · rw [cut,indicator_of_notMem hx,enorm_zero]
    exact zero_le

theorem borel_cut [MeasurableSpace W] {Y : Set X} (hY : MeasurableSet Y) (hH : o.Borel H) :
    o.Borel (cut Y H) := by
  classical
  have he : (A ×ˢ o.cap).restrict (Function.uncurry (cut Y H)) = fun z =>
      if z.val.1 ∈ Y then (A ×ˢ o.cap).restrict (Function.uncurry H) z else 0 :=
    funext fun z => by
      by_cases hz : z.val.1 ∈ Y
      · rw [if_pos hz]
        exact indicator_of_mem hz fun x => H x z.val.2
      · rw [if_neg hz]
        exact indicator_of_notMem hz fun x => H x z.val.2
  rw [Borel,he]
  exact Measurable.ite (hY.preimage (measurable_fst.comp measurable_subtype_coe)) hH
    measurable_const

end Operator

/-- The numerical inequality for the total constant. -/
private theorem constant_le (c : Datum) (e : ℝ) :
    5 / 4 * (radialConstant * c.Λ ^ e) * (4 * √π * c.δ * c.γ) ≤
      64 * c.c * c.Λ ^ (e - 1 / 2) * c.γ := by
  have hΛ := c.Λ_pos
  have hc := c.pos
  have hγ := c.γ_nonneg
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hπ : √2 * π ≤ 6 := by nlinarith [Real.pi_le_four,Real.pi_pos,Real.sqrt_nonneg 2]
  have he : c.Λ ^ e * c.Λ ^ (-(1:ℝ) / 2) = c.Λ ^ (e - 1 / 2) := by
    rw [← Real.rpow_add hΛ]
    congr 1
    ring
  have hs : √(2 * π) * √π = √2 * π := by
    rw [Real.sqrt_mul zero_le_two,mul_assoc,Real.mul_self_sqrt Real.pi_pos.le]
  calc 5 / 4 * (radialConstant * c.Λ ^ e) * (4 * √π * c.δ * c.γ)
      = 10 * (√(2 * π) * √π) * (c.c * (c.Λ ^ e * c.Λ ^ (-(1:ℝ) / 2)) * c.γ) := by
        rw [Datum.δ_eq,radialConstant]
        ring
    _ = 10 * (√2 * π) * (c.c * c.Λ ^ (e - 1 / 2) * c.γ) := by rw [hs,he]
    _ ≤ 64 * (c.c * c.Λ ^ (e - 1 / 2) * c.γ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The angular mean of the radial norms, with all constants. -/
theorem total {X : Type*} [MeasurableSpace X] {A : Set X} (o : Operator A) {a : ℤ} (k : ℕ)
    (ha : a ∈ Icc (-2:ℤ) 1) (e : ℝ) (R : ℝ≥0∞) :
    ENNReal.ofReal ((o.K * o.c) ^ k) * ∫⁻ ω in o.cap, ENNReal.ofReal (o.η ω) *
      (ENNReal.ofReal (5 / 4) * (R * (ENNReal.ofReal (radialConstant * o.Λ ^ e) * o.J a ω))) ∂σ ≤
      ENNReal.ofReal (64 * o.c * (o.K * o.c) ^ k * o.Λ ^ (e - 1 / 2) * o.γ) * R := by
  have hm : Measurable fun ω => ENNReal.ofReal (o.η ω) * o.J a ω :=
    o.borel_η.ennreal_ofReal.mul (o.J_borel a)
  have hΛ := o.Λ_pos
  have hC := radialConstant_pos
  have hK : 0 ≤ (o.K * o.c) ^ k := pow_nonneg (mul_nonneg (zero_le_one.trans o.one_le_K) o.pos.le) _
  have he : ∫⁻ ω in o.cap, ENNReal.ofReal (o.η ω) *
      (ENNReal.ofReal (5 / 4) * (R * (ENNReal.ofReal (radialConstant * o.Λ ^ e) * o.J a ω))) ∂σ =
      (ENNReal.ofReal (5 / 4) * R * ENNReal.ofReal (radialConstant * o.Λ ^ e)) *
        ∫⁻ ω in o.cap, ENNReal.ofReal (o.η ω) * o.J a ω ∂σ := by
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun ω => by ring
  rw [he]
  calc _ ≤ ENNReal.ofReal ((o.K * o.c) ^ k) * ((ENNReal.ofReal (5 / 4) * R *
        ENNReal.ofReal (radialConstant * o.Λ ^ e)) * ENNReal.ofReal (4 * √π * o.δ * o.γ)) := by
        gcongr
        exact Datum.J_mean ha
    _ = ENNReal.ofReal ((o.K * o.c) ^ k) * (ENNReal.ofReal (5 / 4) *
        ENNReal.ofReal (radialConstant * o.Λ ^ e) * ENNReal.ofReal (4 * √π * o.δ * o.γ)) * R := by
        ring
    _ = ENNReal.ofReal ((o.K * o.c) ^ k * (5 / 4 * (radialConstant * o.Λ ^ e) *
        (4 * √π * o.δ * o.γ))) * R := by
        rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hK]
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        refine (mul_le_mul_of_nonneg_left (constant_le o.toDatum e) hK).trans_eq ?_
        ring

namespace Faces

variable {X W : Type*} [MeasurableSpace X] {A : Set X} [NormedAddCommGroup W]
    [MeasurableSpace W] [OpensMeasurableSpace W] {o : Operator A} {V : Measure X} [SigmaFinite V]
    {face : ℝ → Sphere → Measure X} (h : Faces o V face) {a : ℤ} {k : ℕ} {H : X → Sphere → W}
    {q : ℝ≥0∞}

omit [OpensMeasurableSpace W] [MeasurableSpace W] [SigmaFinite V] in
/-- The bulk bound at one angle. -/
theorem angle_bulk (hq : 1 ≤ q) (hq' : q ≠ ⊤) (ω : Sphere) :
    eLpNorm (product o a H ω) q V ≤ ENNReal.ofReal (5 / 4) * (eLpNorm (fun x => H x ω) q V *
      (ENNReal.ofReal (radialConstant * o.Λ ^ (3 / 2 : ℝ)) * o.J a ω)) := by
  have hΛ := o.Λ_pos
  have hS (s : ℝ) : ‖o.F a ω s‖ₑ ≤
      ENNReal.ofReal (radialConstant * o.Λ ^ (3 / 2 : ℝ)) * o.J a ω :=
    (o.F_sup a ω s).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right radialConstant_ge (by positivity))) _)
  set S := ENNReal.ofReal (radialConstant * o.Λ ^ (3 / 2 : ℝ)) * o.J a ω
  have hSt : S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (o.J_lt a ω).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hq'
  have h54 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (5 / 4) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine le_trans ?_ (le_mul_of_one_le_left' h54)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq',eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq']
  simp only [enorm_eq_self]
  calc (∫⁻ x, product o a H ω x ^ q.toReal ∂V) ^ (1 / q.toReal)
      ≤ (∫⁻ x, ‖H x ω‖ₑ ^ q.toReal * S ^ q.toReal ∂V) ^ (1 / q.toReal) := by
        gcongr with x
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact ENNReal.rpow_le_rpow (mul_le_mul_right (hS _) _) hp0.le
    _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hSt),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne',ENNReal.rpow_one]

include h

/-- The bound by the own norm for `2 ≤ q < ∞`. -/
theorem own_bound (ha : a ∈ Icc (-2:ℤ) 1) (hH : o.Borel H) (hq : 2 ≤ q) (hq' : q ≠ ⊤) :
    eLpNorm (o.absolute a k H) q V ≤ ENNReal.ofReal
      (64 * o.c * (o.K * o.c) ^ k * o.Λ ^ (1 - 1 / q.toReal) * o.γ) * own face o.cap q H := by
  have h1 : (1:ℝ≥0∞) ≤ q := one_le_two.trans hq
  have hD : ∀ᵐ ω ∂σ.restrict o.cap, eLpNorm (product o a H ω) q V ≤
      ENNReal.ofReal (5 / 4) * (own face o.cap q H *
        (ENNReal.ofReal (radialConstant * o.Λ ^ (3 / 2 - 1 / q.toReal)) * o.J a ω)) := by
    filter_upwards [own_ae (face := face) (B := o.cap) (q := q) (G := H),
      ae_restrict_mem o.cap_measurable] with ω hN hω
    have := h.angle (a := a) hH hω h1 hq' hN MeasurableSet.univ fun x _ hx => (hx (mem_univ _)).elim
    rw [Measure.restrict_univ] at this
    exact this.trans (mul_le_mul_right (mul_le_mul_right (o.F_bound a ω hq) _) _)
  refine (h.minkowski hH h1 hq' hD).trans ((total o k ha _ _).trans_eq ?_)
  rw [show (3 / 2 - 1 / q.toReal - 1 / 2 : ℝ) = 1 - 1 / q.toReal by ring]

/-- The bound for symbols supported in the levels of a bounded closed interval, `1 ≤ q ≤ 2`. -/
theorem interval_bound (ha : a ∈ Icc (-2:ℤ) 1) (hH : o.Borel H) (hq : 1 ≤ q) (hq' : q ≤ 2)
    {α β : ℝ} (hαβ : α ≤ β) (hs : ∀ x ∈ A, ∀ ω ∈ o.cap, o.u x ω ∉ Icc α β → H x ω = 0) :
    eLpNorm (o.absolute a k H) q V ≤ ENNReal.ofReal (64 * o.c * (o.K * o.c) ^ k * √o.Λ * o.γ *
      (1 + (β - α)) ^ (1 / q.toReal - 1 / 2)) * own face o.cap q H := by
  have ht : q ≠ ⊤ := (hq'.trans_lt ENNReal.ofNat_lt_top).ne
  have hΛ := o.Λ_pos
  have hC := radialConstant_pos
  have hl : 0 ≤ (1 + (β - α)) ^ (1 / q.toReal - 1 / 2) :=
    Real.rpow_nonneg (by linarith) _
  set l := (1 + (β - α)) ^ (1 / q.toReal - 1 / 2)
  have hD : ∀ᵐ ω ∂σ.restrict o.cap, eLpNorm (product o a H ω) q V ≤
      ENNReal.ofReal (5 / 4) * (own face o.cap q H * ENNReal.ofReal l *
        (ENNReal.ofReal (radialConstant * o.Λ ^ (1:ℝ)) * o.J a ω)) := by
    filter_upwards [own_ae (face := face) (B := o.cap) (q := q) (G := H),
      ae_restrict_mem o.cap_measurable] with ω hN hω
    refine (h.angle (a := a) hH hω hq ht hN measurableSet_Icc fun x hx => hs x hx ω hω).trans
      (mul_le_mul_right ?_ _)
    rw [mul_assoc]
    refine mul_le_mul_right ((o.F_interval a ω hq hq' hαβ).trans_eq ?_) _
    rw [← mul_assoc,← ENNReal.ofReal_mul hl,Real.rpow_one]
    congr 2
    ring
  refine (h.minkowski hH hq ht hD).trans ((total o k ha _ _).trans_eq ?_)
  have hK : 0 ≤ (o.K * o.c) ^ k := pow_nonneg (mul_nonneg (zero_le_one.trans o.one_le_K) o.pos.le) _
  have hγ := o.γ_nonneg
  have hc := o.pos
  rw [mul_comm (own face o.cap q H),← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    Real.sqrt_eq_rpow,show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- The bound by the bulk norms of the symbol for `1 ≤ q ≤ ∞`. -/
theorem bulk_bound (ha : a ∈ Icc (-2:ℤ) 1) (hH : o.Borel H) (hq : 1 ≤ q) :
    eLpNorm (o.absolute a k H) q V ≤ ENNReal.ofReal (64 * o.c * (o.K * o.c) ^ k * o.Λ * o.γ) *
      essSup (fun ω => eLpNorm (fun x => H x ω) q V) (σ.restrict o.cap) := by
  set N := essSup (fun ω => eLpNorm (fun x => H x ω) q V) (σ.restrict o.cap)
  have hN : ∀ᵐ ω ∂σ.restrict o.cap, eLpNorm (fun x => H x ω) q V ≤ N := ENNReal.ae_le_essSup _
  have he : ENNReal.ofReal (64 * o.c * (o.K * o.c) ^ k * o.Λ ^ ((3 / 2 : ℝ) - 1 / 2) * o.γ) * N =
      ENNReal.ofReal (64 * o.c * (o.K * o.c) ^ k * o.Λ * o.γ) * N := by norm_num
  rw [← he]
  rcases ne_or_eq q ⊤ with hq' | rfl
  · refine (h.minkowski hH hq hq' (D := fun ω => ENNReal.ofReal (5 / 4) * (N *
      (ENNReal.ofReal (radialConstant * o.Λ ^ (3 / 2 : ℝ)) * o.J a ω))) ?_).trans
      (total o k ha _ _)
    filter_upwards [hN] with ω hω
    exact (angle_bulk hq hq' ω).trans
      (mul_le_mul_right (mul_le_mul_left hω _) _)
  have hG : MeasurableSet {z : X × Sphere |
      (A ×ˢ o.cap).indicator (fun z => ‖H z.1 z.2‖ₑ) z ≤ N} :=
    measurableSet_le (extend_measurable (o.borel_A.prod o.cap_measurable) (Measurable.enorm hH))
      measurable_const
  have h₁ : ∀ᵐ x ∂V, ∀ᵐ ω ∂σ.restrict o.cap,
      (A ×ˢ o.cap).indicator (fun z => ‖H z.1 z.2‖ₑ) (x,ω) ≤ N := by
    refine (Measure.ae_ae_comm (p := fun x ω =>
      (A ×ˢ o.cap).indicator (fun z => ‖H z.1 z.2‖ₑ) (x,ω) ≤ N) hG).mpr ?_
    filter_upwards [hN] with ω hω
    rw [eLpNorm_exponent_top] at hω
    filter_upwards [ENNReal.ae_le_essSup (μ := V) fun x => ‖H x ω‖ₑ] with x hx
    refine le_trans (indicator_le_self' (fun _ _ => zero_le) _) (hx.trans hω)
  rw [eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h₁,h.ae_mem] with x hx hA
  rw [enorm_eq_self]
  refine le_trans ?_ (total o k ha (3 / 2) N)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hx,ae_restrict_mem o.cap_measurable] with ω hω hc
  rw [section_indicator hA hc] at hω
  refine (size_le hA hc).trans (mul_le_mul_right (mul_le_mul_right ?_ _) _)
  have h54 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (5 / 4) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine le_trans (mul_le_mul' hω ((o.F_sup a ω _).trans (mul_le_mul_left ?_ _)))
    (le_mul_of_one_le_left' h54)
  have hΛ := o.Λ_pos
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right radialConstant_ge (by positivity))

omit [NormedAddCommGroup W] [MeasurableSpace W] [OpensMeasurableSpace W] [SigmaFinite V] in
theorem ae_borel {Z : Type*} [MeasurableSpace Z] {f : X → Z} (hf : Measurable (A.restrict f)) :
    AEMeasurable f V := by
  rw [← Measure.restrict_eq_self_of_ae_mem h.ae_mem]
  exact aemeasurable_restrict_of_measurable_subtype o.borel_A hf

omit [SigmaFinite V] in
/-- A finite bound gives absolute convergence almost everywhere. -/
theorem converges (hH : o.Borel H) (hq : q ≠ 0) (hf : eLpNorm (o.absolute a k H) q V ≠ ⊤) :
    ∀ᵐ x ∂V, o.absolute a k H x < ⊤ := by
  rcases eq_or_ne q ⊤ with rfl | hq'
  · rw [eLpNorm_exponent_top] at hf
    filter_upwards [ENNReal.ae_le_essSup (μ := V) fun x => ‖o.absolute a k H x‖ₑ] with x hx
    rw [enorm_eq_self] at hx
    exact hx.trans_lt hf.lt_top
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq'] at hf
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq hq'
    simp only [enorm_eq_self] at hf
    have hi : ∫⁻ x, o.absolute a k H x ^ q.toReal ∂V ≠ ⊤ := fun hi => hf (by
      rw [hi,ENNReal.top_rpow_of_pos (by positivity)])
    filter_upwards [ae_lt_top' ((h.ae_borel (Operator.absolute_borel hH)).pow_const _) hi] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hp).mp hx

/-- The mixed bound in `L^{3/2}` for a symbol with a scalar factor in `L⁶`. -/
theorem mixed_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {H : X → Sphere → W} {M : X → Sphere → ℂ}
    (ha : a ∈ Icc (-2:ℤ) 1) (hH : o.Borel H) (hM : o.Borel M) :
    eLpNorm (o.absolute a k fun x ω => M x ω • H x ω) (3 / 2) V ≤
      ENNReal.ofReal (64 * o.c * (o.K * o.c) ^ k * √o.Λ * o.γ) * (own face o.cap 2 H *
        essSup (fun ω => eLpNorm (fun x => M x ω) 6 V) (σ.restrict o.cap)) := by
  letI := FiniteDimensional.proper_rclike ℂ W
  set N := essSup (fun ω => eLpNorm (fun x => M x ω) 6 V) (σ.restrict o.cap)
  have hN : ∀ᵐ ω ∂σ.restrict o.cap, eLpNorm (fun x => M x ω) 6 V ≤ N := ENNReal.ae_le_essSup _
  have hMH : o.Borel fun x ω => M x ω • H x ω := Measurable.smul hM hH
  have h32 : (3 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h32' : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by
    rw [ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat]
  have h1 : (1:ℝ≥0∞) ≤ 3 / 2 := by
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top h32,h32',ENNReal.toReal_one]
    norm_num
  have hD : ∀ᵐ ω ∂σ.restrict o.cap, eLpNorm (product o a (fun x ω => M x ω • H x ω) ω) (3 / 2) V ≤
      ENNReal.ofReal (5 / 4) * (own face o.cap 2 H * N *
        (ENNReal.ofReal (radialConstant * o.Λ ^ (1:ℝ)) * o.J a ω)) := by
    filter_upwards [own_ae (face := face) (B := o.cap) (q := 2) (G := H),hN,
      ae_restrict_mem o.cap_measurable] with ω hω hNω hc
    have h₂ := h.angle (a := a) hH hc one_le_two ENNReal.ofNat_ne_top hω MeasurableSet.univ
      fun x _ hx => (hx (mem_univ _)).elim
    rw [Measure.restrict_univ] at h₂
    have hF := o.F_bound a ω (le_refl 2)
    rw [ENNReal.toReal_ofNat,show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num] at hF
    have hm : Measurable fun x : A => (⟨(x.val,ω),mk_mem_prod x.property hc⟩ : ↥(A ×ˢ o.cap)) :=
      (measurable_subtype_coe.prodMk measurable_const).subtype_mk
    have hMω : AEMeasurable (fun x => ‖M x ω‖ₑ) V :=
      h.ae_borel ((Measurable.enorm hM).comp hm)
    have hPω : AEMeasurable (product o a H ω) V := h.ae_borel (product_borel hH hc)
    have hol := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (p := 3 / 2) (q := 6) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) V hMω hPω
    have e₁ : eLpNorm (product o a (fun x ω => M x ω • H x ω) ω) (3 / 2) V =
        (∫⁻ x, ((fun x => ‖M x ω‖ₑ) * product o a H ω) x ^ (3 / 2 : ℝ) ∂V) ^ (1 / (3 / 2) : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le h1).ne' h32,h32']
      congr 1
      refine lintegral_congr fun x => ?_
      rw [enorm_eq_self,Pi.mul_apply,product,product,enorm_smul,mul_assoc]
    have e₂ : eLpNorm (fun x => M x ω) 6 V = (∫⁻ x, ‖M x ω‖ₑ ^ (6:ℝ) ∂V) ^ (1 / 6 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),ENNReal.toReal_ofNat]
    have e₃ : eLpNorm (product o a H ω) 2 V =
        (∫⁻ x, product o a H ω x ^ (2:ℝ) ∂V) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),ENNReal.toReal_ofNat]
      simp only [enorm_eq_self]
    rw [e₁]
    refine hol.trans ?_
    rw [← e₂,← e₃]
    refine (mul_le_mul' hNω (h₂.trans (mul_le_mul_right (mul_le_mul_right hF _) _))).trans_eq ?_
    ring
  refine (h.minkowski hMH h1 h32 hD).trans ((total o k ha _ _).trans_eq ?_)
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num,← Real.sqrt_eq_rpow]

end Faces
end Curvature.TransportCap
