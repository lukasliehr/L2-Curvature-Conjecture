import Curvature.Aggregation.CapTransfer.SectionExpansion

/-!
# Absolute integrability of the density of a separated monomial

For Lemma `st:fd144-1:separate`. The monomial is bounded on the two caps by the power of the centre
distance times the constant of the separation lemma, and the radial powers are at most four times
their values at the scale `Λ`. Hence the density is Borel up to a null set and is dominated by a
multiple of the raw length `η_ν η_ν' |v(ξ)v(ξ')| |Y_ω| |Y'_ω'| |O|`.
-/

open Filter Set MeasureTheory Metric
open scoped ComplexConjugate ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open Angular.Assembled (NormalMonomial coefficientSize contract contract_le increments)
open CapInputs
open Initial.Differentiate (unit unit_measurable)
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {e : SliceFrame G.slab} {o : ℕ} {a b c : Type*}
    {κ : GeometryConstants} (P : GeometryPair κ G) {T : NormalMonomial o}
    {C : Contraction o a b c} {i i' : ℤ} {Y : Event → Sphere → EuclideanSpace ℂ a}
    {Y' : Event → Sphere → EuclideanSpace ℂ b} {O : Event → EuclideanSpace ℂ c}

/-! ### Bounds on the caps -/

/-- The components of the monomial on the two caps. -/
theorem monomial_le (x : SlabPoint S) {θ θ' : Sphere} (hθ : θ ∈ P.B 0) (hθ' : θ' ∈ P.B 1)
    (J : Fin o → Fin 3) :
    |monomial e T x.1 θ θ' J| ≤ P.gap ^ T.power * T.bound κ.K := by
  obtain ⟨d,-,hd,hs,-⟩ := (separated e P).expansion T
  have hg : 0 ≤ P.gap ^ T.power := zpow_nonneg P.gap_pos.le _
  have hR : 0 ≤ 2 * max 1 (max κ.A κ.K) * P.spectral.c :=
    mul_nonneg (mul_nonneg two_pos.le (zero_le_one.trans (le_max_left _ _))) P.spectral.c_pos.le
  have hB : 0 ≤ T.bound κ.K := by
    have := κ.one_le_K
    unfold NormalMonomial.bound
    positivity
  have h₁ := (hd x θ hθ θ' hθ' J).tsum_eq
  change _ = monomial e T x.1 θ θ' J at h₁
  have h₂ : ‖monomial e T x.1 θ θ' J‖ₑ ≤ ENNReal.ofReal (P.gap ^ T.power * T.bound κ.K) := by
    rw [← h₁,ENNReal.ofReal_mul hg]
    refine (enorm_tsum_le_tsum_enorm.trans ?_).trans (mul_le_mul' le_rfl hs)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [enorm_mul,Real.enorm_eq_ofReal (show 0 ≤ ‖(P.ν 0 : Space) - P.ν 1‖ ^ T.power from hg)]
    refine mul_le_mul' le_rfl ((contract_le _ ((separated e P).mem_box x hθ hθ')).trans ?_)
    rw [← ENNReal.ofReal_pow hR]
    refine mul_le_mul' ?_ le_rfl
    exact (Finset.single_le_sum (f := fun S => ∑ I, ∑ J, ‖d p.1 p.2 x S I J‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ J)).trans
        (le_iSup (fun x => ∑ S, ∑ I, ∑ J, ‖d p.1 p.2 x S I J‖ₑ) x)
  rwa [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hg hB)] at h₂

/-- The radial powers on the annulus. -/
theorem radial_le {Λ r : ℝ} (hΛ : 0 < Λ) (hr : Λ / 2 ≤ r) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) :
    r ^ (-i) ≤ 4 * Λ ^ (-i) := by
  have hr₀ : 0 < r := (half_pos hΛ).trans_le hr
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  have hn : n ≤ 2 := by exact_mod_cast hi.2
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  have h₁ : (r ^ n)⁻¹ ≤ ((Λ / 2) ^ n)⁻¹ :=
    inv_anti₀ (pow_pos (half_pos hΛ) n) (pow_le_pow_left₀ (half_pos hΛ).le hr n)
  have h₂ : (2:ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hn
  refine h₁.trans ?_
  rw [div_pow,inv_div,div_eq_mul_inv]
  have h₃ : 0 ≤ (Λ ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hΛ.le n)
  nlinarith

variable [Fintype a] [Fintype b] [Fintype c]

/-- The density without the oscillating factor is dominated by the raw length. -/
theorem symbol_le (hi : i ∈ Icc (0:ℤ) 2) (hi' : i' ∈ Icc (0:ℤ) 2) (x : SlabPoint S)
    (z : Space × Space) :
    ‖pairWeight (P.η 0) (P.η 1) P.spectral.v z * separatedSymbol e T C i i' Y Y' O x.1 z‖ₑ ≤
      ENNReal.ofReal (16 * scaleFactor P T i i' * C.size * T.bound κ.K) *
        (‖pairWeight (P.η 0) (P.η 1) P.spectral.v z‖ₑ *
          (‖Y x.1 (unit z.1)‖ₑ * ‖Y' x.1 (unit z.2)‖ₑ * ‖O x.1‖ₑ)) := by
  by_cases hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1
  · have hΛ := ScalarPair.Λ_pos P.spectral
    have h₁ := radial_le hΛ hz.1.1.1 hi
    have h₂ := radial_le hΛ hz.2.1.1 hi'
    have h₃ := C.value_le (fun J => monomial_le (e := e) (T := T) P x hz.1.2 hz.2.2 J)
      (Y x.1 (unit z.1)) (Y' x.1 (unit z.2)) (O x.1)
    have h₄ : ‖separatedSymbol e T C i i' Y Y' O x.1 z‖ ≤
        16 * scaleFactor P T i i' * C.size * T.bound κ.K *
          (‖Y x.1 (unit z.1)‖ * ‖Y' x.1 (unit z.2)‖ * ‖O x.1‖) := by
      have h₅ : 0 ≤ ‖z.1‖ ^ (-i) := zpow_nonneg (norm_nonneg _) _
      have h₆ : 0 ≤ ‖z.2‖ ^ (-i') := zpow_nonneg (norm_nonneg _) _
      rw [separatedSymbol,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg h₅ h₆)]
      calc _ ≤ (4 * P.spectral.Λ ^ (-i)) * (4 * P.spectral.Λ ^ (-i')) *
            (C.size * (P.gap ^ T.power * T.bound κ.K) *
              (‖Y x.1 (unit z.1)‖ * ‖Y' x.1 (unit z.2)‖ * ‖O x.1‖)) :=
            mul_le_mul (mul_le_mul h₁ h₂ h₆ (h₅.trans h₁)) h₃ (norm_nonneg _)
              (mul_nonneg (h₅.trans h₁) (h₆.trans h₂))
        _ = _ := by rw [scaleFactor]; ring
    have h₇ : 0 ≤ 16 * scaleFactor P T i i' * C.size * T.bound κ.K := by
      have := scaleFactor_nonneg P (T := T) (i := i) (i' := i')
      have := C.size_nonneg
      have : 0 ≤ T.bound κ.K := by
        have := κ.one_le_K
        unfold NormalMonomial.bound
        positivity
      positivity
    have h₈ : ‖separatedSymbol e T C i i' Y Y' O x.1 z‖ₑ ≤
        ENNReal.ofReal (16 * scaleFactor P T i i' * C.size * T.bound κ.K) *
          (‖Y x.1 (unit z.1)‖ₑ * ‖Y' x.1 (unit z.2)‖ₑ * ‖O x.1‖ₑ) := by
      rw [← ofReal_norm,← ofReal_norm (Y x.1 (unit z.1)),← ofReal_norm (Y' x.1 (unit z.2)),
        ← ofReal_norm (O x.1),← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),← ENNReal.ofReal_mul h₇]
      exact ENNReal.ofReal_le_ofReal h₄
    rw [enorm_mul]
    refine (mul_le_mul' le_rfl h₈).trans_eq ?_
    ring
  · rw [P.weight_off hz,zero_mul,enorm_zero]
    exact zero_le

/-! ### Measurability -/

section Extension

variable {W : Type*} [Zero W] [MeasurableSpace W]

/-- The extension by zero of an array off the slab and the closed cap. -/
def onCap (m : Fin 2) (X : Event → Sphere → W) : Event × Sphere → W :=
  ((Icc 0 S ×ˢ univ) ×ˢ P.B m).indicator (Function.uncurry X)

theorem onCap_measurable {m : Fin 2} {X : Event → Sphere → W}
    (hX : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B m).restrict (Function.uncurry X))) :
    Measurable (onCap P m X) :=
  TransportCap.extend_measurable
    ((measurableSet_Icc.prod .univ).prod (P.cap m).cap_measurable) hX

omit [MeasurableSpace W] in
theorem onCap_eq {m : Fin 2} (X : Event → Sphere → W) {q : Event} (hq : q.1 ∈ Icc 0 S)
    {θ : Sphere} (hθ : θ ∈ P.B m) : onCap P m X (q,θ) = X q θ :=
  indicator_of_mem (show (q,θ) ∈ (Icc 0 S ×ˢ univ) ×ˢ P.B m from ⟨⟨hq,mem_univ _⟩,hθ⟩) _

end Extension

/-- The extension by zero of the components of the monomial off the slab. -/
def onSlab (e : SliceFrame G.slab) (T : NormalMonomial o) (J : Fin o → Fin 3) :
    Event × (Sphere × Sphere) → ℝ :=
  ((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set (Sphere × Sphere))).indicator
    fun p => monomial e T p.1 p.2.1 p.2.2 J

omit P in
/-- A map on the product with the slab as a map on the subtype of its points. -/
theorem slab_restrict {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {f : Event × Z → W} (hf : Measurable fun p : SlabPoint S × Z => f (p.1.1,p.2)) :
    Measurable (((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Z)).restrict f) := by
  have h₁ : Measurable fun p : ↥((Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Z)) =>
      (⟨p.1.1,p.2.1.1⟩ : SlabPoint S) :=
    Measurable.subtype_mk (measurable_fst.comp measurable_subtype_coe)
  exact hf.comp (h₁.prodMk (measurable_snd.comp measurable_subtype_coe))

omit P in
theorem onSlab_measurable (e : SliceFrame G.slab) (T : NormalMonomial o) (J : Fin o → Fin 3) :
    Measurable (onSlab e T J) :=
  TransportCap.extend_measurable ((measurableSet_Icc.prod .univ).prod .univ)
    (slab_restrict (f := fun p : Event × (Sphere × Sphere) => monomial e T p.1 p.2.1 p.2.2 J)
      (slab_monomial e T J))

omit P in
theorem onSlab_eq (e : SliceFrame G.slab) (T : NormalMonomial o) (J : Fin o → Fin 3) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (θ θ' : Sphere) : onSlab e T J (q,(θ,θ')) = monomial e T q θ θ' J :=
  indicator_of_mem (show (q,(θ,θ')) ∈ (Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ
    (univ : Set (Sphere × Sphere)) from ⟨⟨hq,mem_univ _⟩,mem_univ _⟩) _

omit P [Fintype b] [Fintype c] in
theorem component_measurable (j : a) : Measurable fun x : EuclideanSpace ℂ a => x j :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.measurable

omit P in
/-- The contraction of Borel arrays is Borel. -/
theorem value_measurable {Z : Type*} [MeasurableSpace Z] (C : Contraction o a b c)
    {M : Z → (Fin o → Fin 3) → ℝ} {x : Z → EuclideanSpace ℂ a} {y : Z → EuclideanSpace ℂ b}
    {z : Z → EuclideanSpace ℂ c} (hM : ∀ J, Measurable fun w => M w J)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable fun w => C.value (M w) (x w) (y w) (z w) := by
  unfold Contraction.value
  refine Finset.measurable_fun_sum _ fun s _ => ?_
  have h₁ : Measurable fun w => (M w (C.slot s) : ℂ) := Complex.measurable_ofReal.comp (hM _)
  have h₂ : Measurable fun w => x w (C.first s) := (component_measurable _).comp hx
  have h₃ : Measurable fun w => y w (C.second s) := (component_measurable _).comp hy
  have h₄ : Measurable fun w => z w (C.third s) := (component_measurable _).comp hz
  exact (measurable_const.mul h₁).mul ((h₂.mul h₃).mul h₄)

variable (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 0).restrict (Function.uncurry Y)))
    (hY' : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B 1).restrict (Function.uncurry Y')))
    (hO : Measurable ((Icc 0 S ×ˢ univ).restrict O)) {μ : Measure Event}
    (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S)

theorem weight_measurable : Measurable (pairWeight (P.η 0) (P.η 1) P.spectral.v) := by
  have h₀ : Measurable fun z : Space × Space => P.η 0 (unit z.1) :=
    (P.cap 0).borel_η.comp (unit_measurable.comp measurable_fst)
  have h₁ : Measurable fun z : Space × Space => P.η 1 (unit z.2) :=
    (P.cap 1).borel_η.comp (unit_measurable.comp measurable_snd)
  have h₂ : Measurable fun z : Space × Space => P.spectral.v z.1 :=
    P.spectral.borel.comp measurable_fst
  have h₃ : Measurable fun z : Space × Space => conj (P.spectral.v z.2) :=
    Complex.continuous_conj.measurable.comp (P.spectral.borel.comp measurable_snd)
  exact (Complex.measurable_ofReal.comp (h₀.mul h₁)).mul (h₂.mul h₃)

include hY hY' hO hμ

/-- The raw length of the density is Borel up to a null set. -/
theorem raw_measurable : AEMeasurable (fun p : Event × (Space × Space) =>
    ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
      (‖Y p.1 (unit p.2.1)‖ₑ * ‖Y' p.1 (unit p.2.2)‖ₑ * ‖O p.1‖ₑ)) (μ.prod volume) := by
  have hO₁ := TransportCap.extend_measurable (measurableSet_Icc.prod .univ) hO
  have hu : Measurable fun p : Event × (Space × Space) => (p.1,unit p.2.1) :=
    measurable_fst.prodMk (unit_measurable.comp (measurable_fst.comp measurable_snd))
  have hu' : Measurable fun p : Event × (Space × Space) => (p.1,unit p.2.2) :=
    measurable_fst.prodMk (unit_measurable.comp (measurable_snd.comp measurable_snd))
  have h₁ : Measurable fun p : Event × (Space × Space) =>
      ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
        (‖onCap P 0 Y (p.1,unit p.2.1)‖ₑ *
          ‖onCap P 1 Y' (p.1,unit p.2.2)‖ₑ *
            ‖(Icc (0:ℝ) S ×ˢ (univ : Set Space)).indicator O p.1‖ₑ) :=
    ((weight_measurable P).comp measurable_snd).enorm.mul
      ((((onCap_measurable P hY).comp hu).enorm.mul
        ((onCap_measurable P hY').comp hu').enorm).mul (hO₁.comp measurable_fst).enorm)
  refine ⟨_,h₁,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
  by_cases hz : p.2 ∈ P.annularCap 0 ×ˢ P.annularCap 1
  · rw [onCap_eq _ Y hp hz.1.2,onCap_eq _ Y' hp hz.2.2,
      indicator_of_mem (show p.1 ∈ Icc 0 S ×ˢ univ from ⟨hp,mem_univ _⟩)]
  · rw [P.weight_off hz,enorm_zero,zero_mul,zero_mul]

/-- The density without the oscillating factor is Borel up to a null set. -/
theorem symbol_measurable : AEStronglyMeasurable (fun p : Event × (Space × Space) =>
    pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * separatedSymbol e T C i i' Y Y' O p.1 p.2)
      (μ.prod volume) := by
  have hO₁ := TransportCap.extend_measurable (measurableSet_Icc.prod .univ) hO
  have hu : Measurable fun p : Event × (Space × Space) => (p.1,unit p.2.1) :=
    measurable_fst.prodMk (unit_measurable.comp (measurable_fst.comp measurable_snd))
  have hu' : Measurable fun p : Event × (Space × Space) => (p.1,unit p.2.2) :=
    measurable_fst.prodMk (unit_measurable.comp (measurable_snd.comp measurable_snd))
  have hv : Measurable fun p : Event × (Space × Space) => (p.1,(unit p.2.1,unit p.2.2)) :=
    measurable_fst.prodMk ((unit_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (unit_measurable.comp (measurable_snd.comp measurable_snd)))
  have hr : Measurable fun p : Event × (Space × Space) =>
      ((‖p.2.1‖ ^ (-i) * ‖p.2.2‖ ^ (-i') : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      (((measurable_norm.comp (measurable_fst.comp measurable_snd)).pow_const _).mul
        ((measurable_norm.comp (measurable_snd.comp measurable_snd)).pow_const _))
  have h₁ : Measurable fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
        (((‖p.2.1‖ ^ (-i) * ‖p.2.2‖ ^ (-i') : ℝ) : ℂ) *
          C.value (fun J => onSlab e T J (p.1,(unit p.2.1,unit p.2.2)))
            (onCap P 0 Y (p.1,unit p.2.1)) (onCap P 1 Y' (p.1,unit p.2.2))
              ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).indicator O p.1)) :=
    ((weight_measurable P).comp measurable_snd).mul (hr.mul
      (value_measurable C (fun J => (onSlab_measurable e T J).comp hv)
        ((onCap_measurable P hY).comp hu) ((onCap_measurable P hY').comp hu')
          (hO₁.comp measurable_fst)))
  refine ⟨_,h₁.stronglyMeasurable,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
  by_cases hz : p.2 ∈ P.annularCap 0 ×ˢ P.annularCap 1
  · simp only [onSlab_eq e T _ hp]
    rw [onCap_eq _ Y hp hz.1.2,onCap_eq _ Y' hp hz.2.2,
      indicator_of_mem (show p.1 ∈ Icc 0 S ×ˢ univ from ⟨hp,mem_univ _⟩)]
    rfl
  · rw [P.weight_off hz,zero_mul,zero_mul]

/-- The density of the pairing is absolutely integrable if the raw length is integrable. -/
theorem symbol_integrable (hi : i ∈ Icc (0:ℤ) 2) (hi' : i' ∈ Icc (0:ℤ) 2)
    (hraw : ∫⁻ p : Event × (Space × Space), ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
      (‖Y p.1 (unit p.2.1)‖ₑ * ‖Y' p.1 (unit p.2.2)‖ₑ * ‖O p.1‖ₑ) ∂μ.prod volume ≠ ⊤) :
    Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      separatedSymbol e T C i i' Y Y' O p.1 p.2) (μ.prod volume) := by
  refine ⟨symbol_measurable P hY hY' hO hμ,?_⟩
  refine (lintegral_mono_ae (g := fun p : Event × (Space × Space) =>
    ENNReal.ofReal (16 * scaleFactor P T i i' * C.size * T.bound κ.K) *
      (‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
        (‖Y p.1 (unit p.2.1)‖ₑ * ‖Y' p.1 (unit p.2.2)‖ₑ * ‖O p.1‖ₑ))) ?_).trans_lt ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
    exact symbol_le P hi hi' ⟨p.1,hp⟩ p.2
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hraw)

end Curvature.Aggregation.CapTransfer
