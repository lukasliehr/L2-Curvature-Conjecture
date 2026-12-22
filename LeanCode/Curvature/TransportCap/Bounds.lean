import Curvature.Fourier.Background.Minkowski
import Curvature.TransportCap.Cap

/-!
# Coarea bounds for absolute caps

Step 2 of Lemma `st:a17-transport-cap:coarea` on a measure space with an angular family of level
faces. At a fixed angle the bulk norm of the integrand is a product of a face norm and a radial
norm, since the radial transform is constant on each face. Minkowski's inequality and the mean of
the radial norms over the cap give the four estimates, with one more factor `c_*` than stated in
the lemma.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)

section Own

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]

/-- The own norm, the least extended bound for the face norms off a null set of pairs of an angle
and a level. -/
def own (face : ℝ → Sphere → Measure X) (B : Set Sphere) (q : ℝ≥0∞) (G : X → Sphere → W) :
    ℝ≥0∞ :=
  essSup (fun z : Sphere × ℝ => eLpNorm (fun x => G x z.1) q (face z.2 z.1))
    ((σ.restrict B).prod volume)

variable {face : ℝ → Sphere → Measure X} {B : Set Sphere} {q : ℝ≥0∞} {G : X → Sphere → W}

/-- The own norm is a bound off a null set of pairs, and it is the least one. -/
theorem own_least : (∀ᵐ z ∂(σ.restrict B).prod (volume : Measure ℝ),
      eLpNorm (fun x => G x z.1) q (face z.2 z.1) ≤ own face B q G) ∧
    ∀ N : ℝ≥0∞, (∀ᵐ z ∂(σ.restrict B).prod (volume : Measure ℝ),
      eLpNorm (fun x => G x z.1) q (face z.2 z.1) ≤ N) → own face B q G ≤ N :=
  ⟨ENNReal.ae_le_essSup _,fun N h => essSup_le_of_ae_le N h⟩

theorem own_ae : ∀ᵐ ω ∂σ.restrict B, ∀ᵐ s : ℝ,
    eLpNorm (fun x => G x ω) q (face s ω) ≤ own face B q G :=
  Measure.ae_ae_of_ae_prod own_least.1

/-- A bound on every face bounds the own norm. -/
theorem own_le {N : ℝ≥0∞} (hB : MeasurableSet B)
    (h : ∀ ω ∈ B, ∀ s, eLpNorm (fun x => G x ω) q (face s ω) ≤ N) : own face B q G ≤ N := by
  refine own_least.2 N ?_
  have hp : (σ.restrict B).prod (volume : Measure ℝ) = (σ.prod volume).restrict (B ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hp,ae_restrict_iff' (hB.prod MeasurableSet.univ)]
  exact .of_forall fun z hz => h z.1 hz.1 z.2

theorem own_mono {W' : Type*} [NormedAddCommGroup W'] {G' : X → Sphere → W'}
    (h : ∀ x ω, ‖G x ω‖ₑ ≤ ‖G' x ω‖ₑ) : own face B q G ≤ own face B q G' :=
  own_least.2 _ (own_least.1.mono fun _ hz => (eLpNorm_mono_enorm fun x => h x _).trans hz)

end Own

/-- A measure on the base which is bounded by the integrals over the faces `{u_ω = s}`. For the
slab this is the coarea formula with `n b_ω ≤ 5/4`. -/
structure Faces {X : Type*} [MeasurableSpace X] {A : Set X} (o : Operator A) (V : Measure X)
    (face : ℝ → Sphere → Measure X) : Prop where
  null : V Aᶜ = 0
  coarea : ∀ ω ∈ o.cap, ∀ f : X → ℝ≥0∞, Measurable f →
    ∫⁻ x, f x ∂V ≤ ENNReal.ofReal (5 / 4) * ∫⁻ s, ∫⁻ x, f x ∂face s ω
  level : ∀ ω ∈ o.cap, ∀ s, ∀ᵐ x ∂face s ω, o.u x ω = s

namespace Faces

variable {X W : Type*} [MeasurableSpace X] {A : Set X} [NormedAddCommGroup W]
    [MeasurableSpace W] [OpensMeasurableSpace W] {o : Operator A} {V : Measure X}
    {face : ℝ → Sphere → Measure X} (h : Faces o V face) {a : ℤ} {k : ℕ} {H : X → Sphere → W}
    {q : ℝ≥0∞} {ω : Sphere}

attribute [local irreducible] Datum.F

/-- The product of the lengths of the symbol and of the radial transform. -/
def product (o : Operator A) (a : ℤ) (H : X → Sphere → W) (ω : Sphere) (x : X) : ℝ≥0∞ :=
  ‖H x ω‖ₑ * ‖o.F a ω (o.u x ω)‖ₑ

theorem product_borel (hH : o.Borel H) (hω : ω ∈ o.cap) :
    Measurable (A.restrict (product o a H ω)) := by
  have hm : Measurable fun x : A => (⟨(x.val,ω),mk_mem_prod x.property hω⟩ : ↥(A ×ˢ o.cap)) :=
    (measurable_subtype_coe.prodMk measurable_const).subtype_mk
  exact (((Measurable.enorm hH).comp hm).mul (o.borel_phase.enorm.comp hm))

omit [MeasurableSpace W] [OpensMeasurableSpace W] in
/-- The amplitude of the absolute integrand apart from the angular weight. -/
theorem size_le {x : X} (hx : x ∈ A) (hω : ω ∈ o.cap) : o.size a k H x ω ≤
    ENNReal.ofReal ((o.K * o.c) ^ k) * (ENNReal.ofReal (o.η ω) * product o a H ω x) := by
  have hw : ‖o.w x ω‖ₑ ^ k ≤ ENNReal.ofReal ((o.K * o.c) ^ k) := by
    have h0 := (norm_nonneg _).trans (o.bound_w x hx ω hω)
    rw [ENNReal.ofReal_pow h0,← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (o.bound_w x hx ω hω)) k
  calc o.size a k H x ω = ‖o.w x ω‖ₑ ^ k * (ENNReal.ofReal (o.η ω) * product o a H ω x) := by
        rw [Operator.size,product]
        ring
    _ ≤ _ := mul_le_mul_left hw _

include h

omit [NormedAddCommGroup W] [MeasurableSpace W] [OpensMeasurableSpace W] in
theorem ae_mem : ∀ᵐ x ∂V, x ∈ A := mem_ae_iff.mpr h.null

/-- The coarea bound at one angle. The symbol may be supported in the levels `I`. -/
theorem angle (hH : o.Borel H) (hω : ω ∈ o.cap) (hq : 1 ≤ q) (hq' : q ≠ ⊤) {N : ℝ≥0∞}
    (hN : ∀ᵐ s : ℝ, eLpNorm (fun x => H x ω) q (face s ω) ≤ N) {I : Set ℝ}
    (hI : MeasurableSet I) (hs : ∀ x ∈ A, o.u x ω ∉ I → H x ω = 0) :
    eLpNorm (product o a H ω) q V ≤
      ENNReal.ofReal (5 / 4) * (N * eLpNorm (o.F a ω) q (volume.restrict I)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set p := q.toReal
  have hp : 1 ≤ p := by
    have := ENNReal.toReal_mono hq' hq
    rwa [ENNReal.toReal_one] at this
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : X → ℝ≥0∞ := A.indicator fun x => product o a H ω x ^ p
  have hf : Measurable f := extend_measurable o.borel_A ((product_borel hH hω).pow_const p)
  let g : ℝ → ℝ≥0∞ := I.indicator fun s => ‖o.F a ω s‖ₑ ^ p
  have hg : Measurable g :=
    ((o.F_continuous a ω).measurable.enorm.pow_const p).indicator hI
  have h₁ : ∫⁻ x, product o a H ω x ^ p ∂V = ∫⁻ x, f x ∂V :=
    lintegral_congr_ae (h.ae_mem.mono fun x hx =>
      (indicator_of_mem hx fun x => product o a H ω x ^ p).symm)
  have h₂ : ∀ᵐ s : ℝ, ∫⁻ x, f x ∂face s ω ≤ N ^ p * g s := by
    filter_upwards [hN] with s hs'
    have hle : ∫⁻ x, f x ∂face s ω ≤ ∫⁻ x, ‖H x ω‖ₑ ^ p * g s ∂face s ω := by
      refine lintegral_mono_ae ((h.level ω hω s).mono fun x hx => ?_)
      by_cases hA : x ∈ A
      · simp only [f,indicator_of_mem hA,product]
        rw [hx,ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        by_cases hsI : s ∈ I
        · simp only [g,indicator_of_mem hsI,le_refl]
        · rw [hs x hA (hx ▸ hsI),enorm_zero,ENNReal.zero_rpow_of_pos hp0,zero_mul]
          exact zero_le
      · simp only [f,indicator_of_notMem hA]
        exact zero_le
    have hgt : g s ≠ ⊤ := by
      simp only [g]
      by_cases hsI : s ∈ I
      · rw [indicator_of_mem hsI]
        exact ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top
      · rw [indicator_of_notMem hsI]
        exact ENNReal.zero_ne_top
    refine hle.trans ?_
    rw [lintegral_mul_const' _ _ hgt]
    refine mul_le_mul_left ?_ _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq',one_div,ENNReal.rpow_inv_le_iff hp0] at hs'
    exact hs'
  have h₃ : ∫⁻ x, product o a H ω x ^ p ∂V ≤
      ENNReal.ofReal (5 / 4) * (N ^ p * ∫⁻ s in I, ‖o.F a ω s‖ₑ ^ p) := by
    rw [h₁,← lintegral_indicator hI,← lintegral_const_mul _ hg]
    exact (h.coarea ω hω f hf).trans (mul_le_mul_right (lintegral_mono_ae h₂) _)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq',eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq']
  simp only [enorm_eq_self]
  refine (ENNReal.rpow_le_rpow h₃ (by positivity)).trans ?_
  have hi : 0 ≤ 1 / p := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hi,ENNReal.mul_rpow_of_nonneg _ _ hi,← ENNReal.rpow_mul N,
    mul_one_div_cancel hp0.ne',ENNReal.rpow_one]
  refine mul_le_mul_left ?_ _
  have h54 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (5 / 4) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact (ENNReal.rpow_le_rpow_of_exponent_le h54 ((div_le_one hp0).mpr hp)).trans_eq
    (ENNReal.rpow_one _)

/-- Minkowski's inequality for the absolute cap. -/
theorem minkowski [SigmaFinite V] (hH : o.Borel H) (hq : 1 ≤ q) (hq' : q ≠ ⊤) {D : Sphere → ℝ≥0∞}
    (hD : ∀ᵐ ω ∂σ.restrict o.cap, eLpNorm (product o a H ω) q V ≤ D ω) :
    eLpNorm (o.absolute a k H) q V ≤ ENNReal.ofReal ((o.K * o.c) ^ k) *
      ∫⁻ ω in o.cap, ENNReal.ofReal (o.η ω) * D ω ∂σ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp : 1 ≤ q.toReal := by
    have := ENNReal.toReal_mono hq' hq
    rwa [ENNReal.toReal_one] at this
  have hp0 : 0 < q.toReal := zero_lt_one.trans_le hp
  have hA := h.ae_mem
  have hcap : ∀ᵐ ω ∂σ.restrict o.cap, ω ∈ o.cap := ae_restrict_mem o.cap_measurable
  have hm : AEMeasurable (Function.uncurry (o.size a k H)) (V.prod (σ.restrict o.cap)) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hA,Measure.prod_restrict]
    exact aemeasurable_restrict_of_measurable_subtype (o.borel_A.prod o.cap_measurable)
      (Operator.size_borel hH)
  have hM := Fourier.lintegral_minkowski hp hm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq']
  simp only [enorm_eq_self]
  refine hM.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hD,hcap] with ω hω hc
  have he : (∫⁻ x, o.size a k H x ω ^ q.toReal ∂V) ^ (1 / q.toReal) =
      eLpNorm (fun x => o.size a k H x ω) q V := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq']
    simp only [enorm_eq_self]
  have hpr : eLpNorm (fun x => o.size a k H x ω) q V ≤
      ENNReal.ofReal ((o.K * o.c) ^ k) * ENNReal.ofReal (o.η ω) *
        eLpNorm (product o a H ω) q V := by
    refine (eLpNorm_mono_enorm_ae (g := fun x => (ENNReal.ofReal ((o.K * o.c) ^ k) *
      ENNReal.ofReal (o.η ω)) * product o a H ω x) (hA.mono fun x hx => ?_)).trans ?_
    · simp only [enorm_eq_self,mul_assoc]
      exact size_le hx hc
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq',
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq']
      simp only [enorm_eq_self,ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _
          (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul,mul_one_div_cancel hp0.ne',
        ENNReal.rpow_one,ENNReal.rpow_one]
  change (∫⁻ x, o.size a k H x ω ^ q.toReal ∂V) ^ (1 / q.toReal) ≤ _
  rw [he]
  refine hpr.trans ?_
  rw [mul_assoc]
  gcongr

end Faces
end Curvature.TransportCap
