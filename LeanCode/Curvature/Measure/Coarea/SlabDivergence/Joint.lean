import Curvature.Measure.Coarea.SlabDivergence.Slab

/-!
# The divergence theorem for the product measure

`st:coarea:slab-divergence`, second formula. If the lapse `n` is C¹ up to
the caps, the first formula for `n⁻¹V` gives the formula for `dt dμ`, with
the derivative of `log n` along `V`. The complex linear extension of both
formulas is applied to the real and imaginary parts of the section.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea

open Chart
open Harmonic (X)
open TimeCut (Cut)

section Quotient

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {A : Set M} {f : M → ℝ} {V : ∀ p : M, TangentSpace I p} {a p : M} {F : E → ℝ} {Y : E → E}
    {U W : Set E}

omit [FiniteDimensional ℝ E] in
theorem ScalarRepOn.inv (D : ScalarRepOn I A f a p F U) (hp : p ∈ A)
    (ha : p ∈ (extChartAt I a).source) (h₀ : ∀ q ∈ A, f q ≠ 0) :
    ScalarRepOn I A (fun q => (f q)⁻¹) a p (fun y => (F y)⁻¹) (U ∩ F ⁻¹' {0}ᶜ) := by
  refine ⟨D.regular.continuousOn.isOpen_inter_preimage D.isOpen isOpen_compl_singleton,
    ⟨D.mem,?_⟩,(D.regular.mono inter_subset_left).inv fun y hy => hy.2,
    fun z hz hs hu => by rw [D.agrees z hz hs hu.1]⟩
  rw [mem_preimage,D.agrees p hp ha D.mem]
  exact h₀ p hp

omit [FiniteDimensional ℝ E] in
theorem ScalarRepOn.log (D : ScalarRepOn I A f a p F U) (hp : p ∈ A)
    (ha : p ∈ (extChartAt I a).source) (h₀ : ∀ q ∈ A, f q ≠ 0) :
    ScalarRepOn I A (fun q => Real.log (f q)) a p (fun y => Real.log (F y)) (U ∩ F ⁻¹' {0}ᶜ) := by
  refine ⟨D.regular.continuousOn.isOpen_inter_preimage D.isOpen isOpen_compl_singleton,
    ⟨D.mem,?_⟩,(D.regular.mono inter_subset_left).log fun y hy => hy.2,
    fun z hz hs hu => by rw [D.agrees z hz hs hu.1]⟩
  rw [mem_preimage,D.agrees p hp ha D.mem]
  exact h₀ p hp

omit [FiniteDimensional ℝ E] in
theorem FieldRepOn.smul (C : FieldRepOn I A V a p Y U) (D : ScalarRepOn I A f a p F W) :
    FieldRepOn I A (fun q => f q • V q) a p (fun y => F y • Y y) (U ∩ W) :=
  ⟨C.isOpen.inter D.isOpen,⟨C.mem,D.mem⟩,(D.regular.mono inter_subset_right).smul
    (C.regular.mono inter_subset_left),fun z hz hs hu => by
      rw [D.agrees z hz hs hu.2,C.agrees z hz hs hu.1,map_smul]⟩

omit [FiniteDimensional ℝ E] in
theorem IsC1ScalarOn.inv (hf : IsC1ScalarOn I A f) (h₀ : ∀ q ∈ A, f q ≠ 0) :
    IsC1ScalarOn I A fun q => (f q)⁻¹ := fun p hp a ha => by
  obtain ⟨F,U,D⟩ := hf p hp a ha
  exact ⟨_,_,D.inv hp ha h₀⟩

omit [FiniteDimensional ℝ E] in
theorem IsC1FieldOn.smul (hV : IsC1FieldOn I A V) (hf : IsC1ScalarOn I A f) :
    IsC1FieldOn I A fun q => f q • V q := fun p hp a ha => by
  obtain ⟨F,W,D⟩ := hf p hp a ha
  obtain ⟨Y,U,C⟩ := hV p hp a ha
  exact ⟨_,_,C.smul D⟩

end Quotient

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The divergence of a field divided by a positive function. -/
theorem divergenceOn_quotient {K : Time.Domain} (C : TimeCut.Structure I t K)
    (hg : IsLorentzian I g) {V : ∀ p : M, TangentSpace I p} {f : M → ℝ}
    (hV : IsC1FieldOn I (t ⁻¹' K.carrier) V) (hf : IsC1ScalarOn I (t ⁻¹' K.carrier) f)
    (h₀ : ∀ q ∈ t ⁻¹' K.carrier, f q ≠ 0) (p : Cut t K) :
    divergenceOn I g (t ⁻¹' K.carrier) (fun q => (f q)⁻¹ • V q) p.val =
      (f p.val)⁻¹ * (divergenceOn I g (t ⁻¹' K.carrier) V p.val -
        derivativeOn I (t ⁻¹' K.carrier) (fun q => Real.log (f q)) V p.val) := by
  let b := stdOrthonormalBasis ℝ E
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨Y,U,D⟩ := hV p.val p.property p.val ha
  obtain ⟨F,W,Φ⟩ := hf p.val p.property p.val ha
  obtain ⟨G,Q,B⟩ := hg.toSmoothMetric.local_extension p.val p.val ha
  let x := extChartAt I p.val p.val
  have hFx : F x = f p.val := Φ.agrees p.val p.property ha Φ.mem
  have hF₀ : F x ≠ 0 := by rw [hFx]; exact h₀ p.val p.property
  have hF : DifferentiableAt ℝ F x :=
    (Φ.regular.contDiffAt (Φ.isOpen.mem_nhds Φ.mem)).differentiableAt one_ne_zero
  have hρ : DifferentiableAt ℝ (fun y => metricDensity b (G y)) x :=
    ((B.metric.density_smooth b).contDiffAt (B.metric.isOpen.mem_nhds B.mem)).differentiableAt
      (by simp)
  have hY : DifferentiableAt ℝ Y x :=
    (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  let Z := fun y => metricDensity b (G y) • Y y
  have hZ : DifferentiableAt ℝ Z x := hρ.smul hY
  have he : (fun y => metricDensity b (G y) • ((F y)⁻¹ • Y y)) = fun y => (F y)⁻¹ • Z y :=
    funext fun y => smul_comm _ _ _
  have hd : fderiv ℝ (fun y => (F y)⁻¹ • Z y) x = (F x)⁻¹ • fderiv ℝ Z x +
      (-(F x ^ 2)⁻¹ • fderiv ℝ F x).smulRight (Z x) := by
    have h₁ : HasFDerivAt (fun y => (F y)⁻¹) (-(F x ^ 2)⁻¹ • fderiv ℝ F x) x :=
      (hasDerivAt_inv hF₀).comp_hasFDerivAt x hF.hasFDerivAt
    exact (h₁.fun_smul hZ.hasFDerivAt).fderiv
  have htr (v : E →L[ℝ] ℝ) (w : E) : traceL (v.smulRight w) = v w :=
    LinearMap.trace_smulRight v.toLinearMap w
  have hlog : fderiv ℝ (fun y => Real.log (F y)) x = (F x)⁻¹ • fderiv ℝ F x :=
    (hF.hasFDerivAt.log hF₀).fderiv
  have hρ₀ : metricDensity b (G x) ≠ 0 :=
    (metricDensity_pos b (B.metric.invertible _ B.mem)).ne'
  rw [C.divergenceOn_extension B (D.smul (Φ.inv p.property ha h₀)),
    C.divergenceOn_extension B D,C.derivativeOn_extension (Φ.log p.property ha h₀)]
  change (metricDensity b (G x))⁻¹ * traceL (fderiv ℝ
    (fun y => metricDensity b (G y) • ((F y)⁻¹ • Y y)) x) = (f p.val)⁻¹ *
      ((metricDensity b (G x))⁻¹ * traceL (fderiv ℝ Z x) -
        fderiv ℝ (fun y => Real.log (F y)) x (chartD I p.val p.val (V p.val)))
  rw [he,hd,hlog,map_add,map_smul,htr,← D.agrees p.val p.property ha D.mem,← hFx]
  change (metricDensity b (G x))⁻¹ * ((F x)⁻¹ * traceL (fderiv ℝ Z x) +
    -(F x ^ 2)⁻¹ * fderiv ℝ F x (metricDensity b (G x) • Y x)) = (F x)⁻¹ *
      ((metricDensity b (G x))⁻¹ * traceL (fderiv ℝ Z x) - (F x)⁻¹ * fderiv ℝ F x (Y x))
  rw [map_smul,smul_eq_mul]
  field_simp
  ring

namespace TemporalSlab

local notation "S" => 𝓘(ℝ,X)

variable {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace X (P r)] {j : ∀ r, P r → M} (h : TemporalSlab (V := X) I g J t P j)
    [∀ r, IsManifold S ∞ (P r)] (hatlas : HasChartExtensions I I (id : M → M)) {t₁ t₂ : J}
    (hs : t₁.val < t₂.val) [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : OrthonormalBasis ι ℝ E)
    (b : OrthonormalBasis κ ℝ X) {V : ∀ p : M, TangentSpace I p} {L : Set M} (hL : IsCompact L)

/-- The integrand of the second formula. -/
def _root_.Curvature.Coarea.slabTerm (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (A : Set M) (V : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  divergenceOn I g A V p - derivativeOn I A (fun q => Real.log (lapse I g t q)) V p

omit [MeasurableSpace E] [BorelSpace E] in
include h hatlas hL hs in
/-- **Lemma** `st:coarea:slab-divergence`, second formula. -/
theorem slab_divergence_joint (hV : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) V)
    (hn : IsC1ScalarOn I (t ⁻¹' Icc t₁.val t₂.val) (lapse I g t))
    (h₀ : ∀ p ∈ t ⁻¹' Icc t₁.val t₂.val, p ∉ L → V p = 0) :
    IntegrableOn (slabTerm I g t (t ⁻¹' Icc t₁.val t₂.val) V) (t ⁻¹' Icc t₁.val t₂.val)
      (h.joint b) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val →
      Integrable (fun q => mvfderiv I t (j r q) (V (j r q))) (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val, slabTerm I g t (t ⁻¹' Icc t₁.val t₂.val) V p ∂h.joint b =
      (∫ q, mvfderiv I t (j t₂ q) (V (j t₂ q)) ∂h.sliceVolume b t₂) -
        ∫ q, mvfderiv I t (j t₁ q) (V (j t₁ q)) ∂h.sliceVolume b t₁ := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let a := stdOrthonormalBasis ℝ E
  let A := t ⁻¹' Icc t₁.val t₂.val
  let n := lapse I g t
  have hn₀ (q : M) : n q ≠ 0 := (h.lapse_pos q).ne'
  have hA : MeasurableSet A := (isClosed_Icc.preimage h.clock.continuous).measurableSet
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  have hW : IsC1FieldOn I A fun q => (n q)⁻¹ • V q := hV.smul (hn.inv fun q _ => hn₀ q)
  obtain ⟨h₁,h₂,h₃⟩ := h.slab_divergence hatlas hs a b hL hW fun p hp hq => by
    rw [h₀ p hp hq,smul_zero]
  have hflux (q : M) : n q * mvfderiv I t q ((n q)⁻¹ • V q) = mvfderiv I t q (V q) := by
    rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ (hn₀ q)]
  have hdiv : ∀ p ∈ A, divergenceOn I g A (fun q => (n q)⁻¹ • V q) p =
      (n p)⁻¹ * slabTerm I g t A V p := fun p hp =>
    divergenceOn_quotient C h.metric hV hn (fun q _ => hn₀ q) ⟨p,hp⟩
  have hm : Measurable fun p => ENNReal.ofReal (n p)⁻¹ :=
    (h.lapse_continuous.inv₀ hn₀).measurable.ennreal_ofReal
  have hr (p : M) : (ENNReal.ofReal (n p)⁻¹).toReal = (n p)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (h.lapse_pos p).le)
  have hfin : ∀ᵐ p ∂(h.dV a).restrict A, ENNReal.ofReal (n p)⁻¹ < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hj : (h.joint b).restrict A =
      ((h.dV a).restrict A).withDensity fun p => ENNReal.ofReal (n p)⁻¹ := by
    rw [h.joint_eq_withDensity a b,restrict_withDensity hA]
  have he : EqOn (divergenceOn I g A fun q => (n q)⁻¹ • V q)
      (fun p => (ENNReal.ofReal (n p)⁻¹).toReal • slabTerm I g t A V p) A := fun p hp => by
    refine (hdiv p hp).trans ?_
    change _ = (ENNReal.ofReal (n p)⁻¹).toReal * _
    rw [hr]
  refine ⟨?_,fun r hr => ?_,?_⟩
  · rw [IntegrableOn,hj,integrable_withDensity_iff_integrable_smul' hm hfin]
    exact (integrableOn_congr_fun he hA).mp h₁
  · exact (h₂ r hr).congr (.of_forall fun q => hflux (j r q))
  · rw [hj,integral_withDensity_eq_integral_toReal_smul hm hfin,← setIntegral_congr_fun hA he]
    refine h₃.trans ?_
    exact congrArg₂ (· - ·) (integral_congr_ae (.of_forall fun q => hflux (j t₂ q)))
      (integral_congr_ae (.of_forall fun q => hflux (j t₁ q)))

/-! ### Complexified sections

A section of the complexified bundle is `V + iW` with real sections `V` and
`W`. The operators act complex linearly. -/

/-- The complex linear extension of a real functional of sections. -/
def _root_.Curvature.Coarea.complexPart (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

section Complex

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {x y : α → ℝ}

theorem _root_.Curvature.Coarea.complexPart_integrable (hx : Integrable x μ)
    (hy : Integrable y μ) : Integrable (fun p => complexPart (x p) (y p)) μ :=
  hx.ofReal.add (hy.ofReal.mul_const _)

theorem _root_.Curvature.Coarea.complexPart_integral (hx : Integrable x μ)
    (hy : Integrable y μ) : ∫ p, complexPart (x p) (y p) ∂μ =
      complexPart (∫ p, x p ∂μ) (∫ p, y p ∂μ) := by
  unfold complexPart
  rw [integral_add hx.ofReal (hy.ofReal.mul_const _),integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal]

theorem _root_.Curvature.Coarea.complexPart_sub (x y z w : ℝ) :
    complexPart (x - z) (y - w) = complexPart x y - complexPart z w := by
  unfold complexPart
  push_cast
  ring

end Complex

variable {W : ∀ p : M, TangentSpace I p}

include h hatlas hL hs in
/-- **Lemma** `st:coarea:slab-divergence`, first formula for a complexified section `V + iW`. -/
theorem slab_divergence_complex (hV : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) V)
    (hW : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) W)
    (h₀ : ∀ p ∈ t ⁻¹' Icc t₁.val t₂.val, p ∉ L → V p = 0 ∧ W p = 0) :
    IntegrableOn (fun p => complexPart (divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V p)
      (divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) W p)) (t ⁻¹' Icc t₁.val t₂.val) (h.dV a) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val → Integrable (fun q => (lapse I g t (j r q) : ℂ) *
      complexPart (mvfderiv I t (j r q) (V (j r q))) (mvfderiv I t (j r q) (W (j r q))))
        (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val,
        complexPart (divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V p)
          (divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) W p) ∂h.dV a =
      (∫ q, (lapse I g t (j t₂ q) : ℂ) * complexPart (mvfderiv I t (j t₂ q) (V (j t₂ q)))
        (mvfderiv I t (j t₂ q) (W (j t₂ q))) ∂h.sliceVolume b t₂) -
      ∫ q, (lapse I g t (j t₁ q) : ℂ) * complexPart (mvfderiv I t (j t₁ q) (V (j t₁ q)))
        (mvfderiv I t (j t₁ q) (W (j t₁ q))) ∂h.sliceVolume b t₁ := by
  obtain ⟨v₁,v₂,v₃⟩ := h.slab_divergence hatlas hs a b hL hV fun p hp hq => (h₀ p hp hq).1
  obtain ⟨w₁,w₂,w₃⟩ := h.slab_divergence hatlas hs a b hL hW fun p hp hq => (h₀ p hp hq).2
  have hc (r : J) : (fun q => (lapse I g t (j r q) : ℂ) *
      complexPart (mvfderiv I t (j r q) (V (j r q))) (mvfderiv I t (j r q) (W (j r q)))) =
      fun q => complexPart (lapse I g t (j r q) * mvfderiv I t (j r q) (V (j r q)))
        (lapse I g t (j r q) * mvfderiv I t (j r q) (W (j r q))) := by
    funext q
    unfold complexPart
    push_cast
    ring
  have h₁ : t₁.val ∈ Icc t₁.val t₂.val := left_mem_Icc.mpr hs.le
  have h₂ : t₂.val ∈ Icc t₁.val t₂.val := right_mem_Icc.mpr hs.le
  refine ⟨complexPart_integrable v₁ w₁,fun r hr => ?_,?_⟩
  · rw [hc]
    exact complexPart_integrable (v₂ r hr) (w₂ r hr)
  · rw [hc,hc,complexPart_integral v₁ w₁,complexPart_integral (v₂ _ h₂) (w₂ _ h₂),
      complexPart_integral (v₂ _ h₁) (w₂ _ h₁),← complexPart_sub,v₃,w₃]

omit [MeasurableSpace E] [BorelSpace E] in
include h hatlas hL hs in
/-- **Lemma** `st:coarea:slab-divergence`, second formula for a complexified section `V + iW`. -/
theorem slab_divergence_joint_complex (hV : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) V)
    (hW : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) W)
    (hn : IsC1ScalarOn I (t ⁻¹' Icc t₁.val t₂.val) (lapse I g t))
    (h₀ : ∀ p ∈ t ⁻¹' Icc t₁.val t₂.val, p ∉ L → V p = 0 ∧ W p = 0) :
    IntegrableOn (fun p => complexPart (slabTerm I g t (t ⁻¹' Icc t₁.val t₂.val) V p)
      (slabTerm I g t (t ⁻¹' Icc t₁.val t₂.val) W p)) (t ⁻¹' Icc t₁.val t₂.val) (h.joint b) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val → Integrable (fun q =>
      complexPart (mvfderiv I t (j r q) (V (j r q))) (mvfderiv I t (j r q) (W (j r q))))
        (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val,
        complexPart (slabTerm I g t (t ⁻¹' Icc t₁.val t₂.val) V p)
          (slabTerm I g t (t ⁻¹' Icc t₁.val t₂.val) W p) ∂h.joint b =
      (∫ q, complexPart (mvfderiv I t (j t₂ q) (V (j t₂ q)))
        (mvfderiv I t (j t₂ q) (W (j t₂ q))) ∂h.sliceVolume b t₂) -
      ∫ q, complexPart (mvfderiv I t (j t₁ q) (V (j t₁ q)))
        (mvfderiv I t (j t₁ q) (W (j t₁ q))) ∂h.sliceVolume b t₁ := by
  obtain ⟨v₁,v₂,v₃⟩ := h.slab_divergence_joint hatlas hs b hL hV hn fun p hp hq => (h₀ p hp hq).1
  obtain ⟨w₁,w₂,w₃⟩ := h.slab_divergence_joint hatlas hs b hL hW hn fun p hp hq => (h₀ p hp hq).2
  have h₁ : t₁.val ∈ Icc t₁.val t₂.val := left_mem_Icc.mpr hs.le
  have h₂ : t₂.val ∈ Icc t₁.val t₂.val := right_mem_Icc.mpr hs.le
  refine ⟨complexPart_integrable v₁ w₁,fun r hr => complexPart_integrable (v₂ r hr) (w₂ r hr),?_⟩
  rw [complexPart_integral v₁ w₁,complexPart_integral (v₂ _ h₂) (w₂ _ h₂),
    complexPart_integral (v₂ _ h₁) (w₂ _ h₁),← complexPart_sub,v₃,w₃]

end TemporalSlab

end Curvature.Coarea
