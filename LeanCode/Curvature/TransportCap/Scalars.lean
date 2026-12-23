import Curvature.TransportCap.Physical

/-!
# Caps of real scalar symbols

The caps `A_ν^k[F]` of Definition `st:fm139-1:transport-data` for real symbols `F`. They are the
caps of Definition `st:fm139-1:cap-data` with values in `ℂ`, so the coarea estimates apply to
them. The absolute cap is monotone and subadditive in the symbol, the signed cap is linear at the
points of absolute convergence, and its length does not depend on the frame.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Tensor (ComplexTensor)

theorem enorm_scale {x y C : ℝ} (h : |x| ≤ C * |y|) : ‖x‖ₑ ≤ ENNReal.ofReal C * ‖y‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_mul' (abs_nonneg y)]
  exact ENNReal.ofReal_le_ofReal h

section Scale

variable {X W W' : Type*} [MeasurableSpace X] [NormedAddCommGroup W] [NormedAddCommGroup W']

theorem norm_scale {V V' : Type*} [ENorm V] [ENorm V'] {μ : Measure X} {f : X → V} {g : X → V'}
    {C : ℝ} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal C * ‖g x‖ₑ) (q : ℝ≥0∞) :
    eLpNorm f q μ ≤ ENNReal.ofReal C * eLpNorm g q μ := by
  have h1 : ∀ᵐ x ∂μ, ‖(‖f x‖ₑ : ℝ≥0∞)‖ₑ ≤ (C.toNNReal : ℝ≥0∞) * ‖(‖g x‖ₑ : ℝ≥0∞)‖ₑ :=
    h.mono fun x hx => by
      rw [enorm_eq_self,enorm_eq_self]
      exact hx
  calc eLpNorm f q μ ≤ eLpNorm (fun x => ‖f x‖ₑ) q μ :=
        eLpNorm_mono_enorm fun x => (enorm_eq_self _).ge
    _ ≤ C.toNNReal * eLpNorm (fun x => ‖g x‖ₑ) q μ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul' h1 q
    _ ≤ _ := mul_le_mul_right (eLpNorm_mono_enorm fun x => (enorm_eq_self _).le) _

/-- The first variable of almost every pair of an angle and a level is in the cap. -/
theorem ae_cap {B : Set Sphere} (hB : MeasurableSet B) :
    ∀ᵐ z ∂(σ.restrict B).prod (volume : Measure ℝ), z.1 ∈ B := by
  have hp : (σ.restrict B).prod (volume : Measure ℝ) = (σ.prod volume).restrict (B ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hp]
  exact (ae_restrict_mem (hB.prod MeasurableSet.univ)).mono fun _ hz => hz.1

theorem own_scale {face : ℝ → Sphere → Measure X} {B : Set Sphere} {q : ℝ≥0∞}
    {F : X → Sphere → W} {F' : X → Sphere → W'} {C : ℝ}
    (h : ∀ᵐ z ∂(σ.restrict B).prod (volume : Measure ℝ), ∀ᵐ x ∂face z.2 z.1,
      ‖F x z.1‖ₑ ≤ ENNReal.ofReal C * ‖F' x z.1‖ₑ) :
    own face B q F ≤ ENNReal.ofReal C * own face B q F' := by
  refine own_least.2 _ ?_
  filter_upwards [h,(own_least (face := face) (B := B) (q := q) (G := F')).1] with z hz hN
  exact (norm_scale hz q).trans (mul_le_mul_right hN _)

theorem mixed_scale {Z V V' : Type*} [MeasurableSpace Z] [ENorm V] [ENorm V'] {ζ : Measure Z}
    {I : Set ℝ} {q r : ℝ≥0∞} {H : ℝ × Z → V} {H' : ℝ × Z → V'} {C : ℝ} (hI : MeasurableSet I)
    (h : ∀ t ∈ I, ∀ z, ‖H (t,z)‖ₑ ≤ ENNReal.ofReal C * ‖H' (t,z)‖ₑ) :
    mixed ζ I q r H ≤ ENNReal.ofReal C * mixed ζ I q r H' := by
  refine norm_scale (.of_forall fun z => ?_) q
  rw [enorm_eq_self,enorm_eq_self]
  exact norm_scale ((ae_restrict_mem hI).mono fun t ht => h t ht z) r

end Scale

namespace Transport

variable {S K : ℝ} (G : Transport S K) {p : ℝ × Space} {θ : Sphere}

/-- The coefficient `d = k(N,N) - N log n`, with `k(X,Y) = -g(D_X T,Y)`. -/
theorem d_eq (p : ℝ × Space) (θ : Sphere) : G.d p θ = G.slab.k p (G.N p θ) (G.N p θ) -
    diff (Time.Domain.closedInterval G.pos) (fun q => Real.log (G.slab.n q)) p (0,G.N p θ) := rfl

/-- The null second form is `g(D_{ΠX} L,ΠY)` with the projection `Π` to the screen, so it is
extended by zero on the normal. -/
theorem chi_eq (b : Basis (Fin 3) ℝ Space) (p : ℝ × Space) (θ : Sphere)
    (I : Tensor.Index (Fin 3) 0 2) : Tensor.complexComponents b (G.chi p θ) I =
      (G.slab.metric p (G.slab.cov p (fun q => G.L q θ) (G.phase.proj p θ (0,b (I.2 0))))
        (G.phase.proj p θ (0,b (I.2 1))) : ℂ) := spatial_components b _ I

/-- The trace-free part is jointly Borel. -/
theorem borel_hat : BorelTensor (Time.Domain.closedInterval G.pos) univ G.hat := by
  have h1 := borel_chi G.phase
  have h2 := borel_screen G.phase
  have h3 := h1.combine h2 (x := fun _ => 1) (y := fun z => -(G.tau z.1 z.2 / 2)) measurable_const
    ((joint_borel (joint_tau G.phase)).div_const 2).neg
  refine Eq.mp (congrArg _ (funext fun p => funext fun θ => ?_)) h3
  have h4 := chiSlots_split G.phase p θ
  change (1:ℝ) • chiSlots G.phase p θ +
    (-(Optical.PhaseSlab.tau G.phase p θ / 2)) • screenSlots G.phase p θ = hatSlots G.phase p θ
  rw [h4]
  module

theorem ae_slab : ∀ᵐ p ∂G.V, p.1 ∈ Icc 0 S :=
  (show ∀ᵐ p ∂G.V, p ∈ space G.family.J Space from mem_ae_iff.mpr G.family.dV_compl).mono
    fun _ hp => hp.1

theorem norm_scale {f g : ℝ × Space → ℝ} {C : ℝ} {q : ℝ≥0∞}
    (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |f p| ≤ C * |g p|) :
    eLpNorm f q G.V ≤ ENNReal.ofReal C * eLpNorm g q G.V :=
  TransportCap.norm_scale (G.ae_slab.mono fun p hp => enorm_scale (h p hp)) q

/-- A function which is Borel on the slab is measurable for the volume. -/
theorem ae_borel {Z : Type*} [MeasurableSpace Z] {f : ℝ × Space → Z}
    (hf : Measurable ((space (Time.Domain.closedInterval G.pos) Space).restrict f)) :
    AEMeasurable f G.V := by
  rw [← Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ p ∂G.V, p ∈ space G.family.J Space from mem_ae_iff.mpr G.family.dV_compl)]
  exact aemeasurable_restrict_of_measurable_subtype space_measurable hf

end Transport

namespace Cap

variable {S K : ℝ} {G : Transport S K} (c : Cap G) {a : ℤ} {k : ℕ}
    {F F' F'' : ℝ × Space → Sphere → ℝ} {p : ℝ × Space} {q : ℝ≥0∞} {C : ℝ}

/-- The slab `[0,S] × ℝ³`. -/
abbrev slab (_ : Cap G) : Set (ℝ × Space) := space (Time.Domain.closedInterval G.pos) Space

/-- The real symbols which are Borel on the slab and the cap. -/
def Symbol (F : ℝ × Space → Sphere → ℝ) : Prop :=
  Measurable ((c.slab ×ˢ c.cap).restrict (Function.uncurry F))

theorem own_scale (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |F p θ| ≤ C * |F' p θ|) :
    c.own q F ≤ ENNReal.ofReal C * c.own q F' :=
  TransportCap.own_scale ((ae_cap c.cap_measurable).mono fun z hz =>
    (G.family.face_mem z.2 z.1).mono fun p hp => enorm_scale (h p hp.1 z.1 hz))

theorem Q_scale {f g : ℝ × Space → ℝ} (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → |f p| ≤ C * |g p|) :
    c.Q f ≤ ENNReal.ofReal C * c.Q g := by
  let x := (G.chart c.ν).point
  change mixed volume (Icc 0 S) ⊤ 2 (fun q => f (x q)) ≤
    ENNReal.ofReal C * mixed volume (Icc 0 S) ⊤ 2 fun q => g (x q)
  exact mixed_scale measurableSet_Icc fun t ht z => enorm_scale (h (x (t,z)) ht)

variable {c} in
/-- A real symbol as a symbol with values in `ℂ`. -/
theorem Symbol.complex (hF : c.Symbol F) (e : SliceFrame G.slab) :
    (c.capData.operator e).Borel fun p θ => (F p θ : ℂ) := Complex.measurable_ofReal.comp hF

private theorem real_enorm (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ :=
  (ofReal_norm _).symm.trans ((congrArg ENNReal.ofReal (Complex.norm_real x)).trans (ofReal_norm x))

theorem absolute_eq (e : SliceFrame G.slab) (hp : p.1 ∈ Icc 0 S) :
    (c.capData.operator e).absolute a k (fun p θ => (F p θ : ℂ)) p = c.absolute a k F p := by
  refine lintegral_congr fun θ => ?_
  have h1 : ‖(c.capData.operator e).w p θ‖ₑ = ENNReal.ofReal (G.slab.length p (c.w p θ)) :=
    (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (e.vector_norm hp _))
  rw [Operator.size,h1,real_enorm]
  rfl

theorem absolute_norm (e : SliceFrame G.slab) : eLpNorm (c.absolute a k F) q G.V =
    eLpNorm ((c.capData.operator e).absolute a k fun p θ => (F p θ : ℂ)) q G.V :=
  eLpNorm_congr_ae (G.ae_slab.mono fun _ hp => (c.absolute_eq e hp).symm)

theorem signed_le (e : SliceFrame G.slab) (hp : p.1 ∈ Icc 0 S) :
    ‖c.signed e a k F p‖ₑ ≤ c.absolute a k F p :=
  (Operator.signed_le (o := c.capData.operator e) p).trans_eq (c.absolute_eq e hp)

/-- The length of a cap does not depend on the frame. -/
theorem signed_norm (e e' : SliceFrame G.slab) (hp : p.1 ∈ Icc 0 S) :
    ‖c.signed e' a k F p‖ = ‖c.signed e a k F p‖ := by
  have h := c.capData.signed_turn e e' (a := a) (k := k) hp (LinearIsometry.id (R := ℂ) (E := ℂ))
    (f := fun p θ => (F p θ : ℂ)) (g := fun p θ => (F p θ : ℂ)) fun _ => rfl
  exact (congrArg norm h).trans
    ((LinearIsometry.norm_map _ _).trans (LinearIsometry.norm_map _ _))

theorem absolute_borel (hF : c.Symbol F) : Measurable (c.slab.restrict (c.absolute a k F)) := by
  obtain ⟨e⟩ := exists_frame G.slab
  refine Eq.mp (congrArg Measurable (funext fun p => ?_))
    (Operator.absolute_borel (o := c.capData.operator e) (a := a) (k := k) (hF.complex e))
  exact c.absolute_eq e p.property.1

theorem signed_borel (e : SliceFrame G.slab) (hF : c.Symbol F) :
    Measurable (c.slab.restrict (c.signed e a k F)) :=
  Operator.signed_borel (o := c.capData.operator e) (hF.complex e)

section Rules

theorem absolute_scale (h : ∀ θ ∈ c.cap, |F p θ| ≤ C * |F' p θ|) :
    c.absolute a k F p ≤ ENNReal.ofReal C * c.absolute a k F' p := by
  rw [absolute,absolute,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' c.cap_measurable fun θ hθ => ?_
  calc _ ≤ ENNReal.ofReal (c.η θ) * ENNReal.ofReal (G.slab.length p (c.w p θ)) ^ k *
        (ENNReal.ofReal C * ‖F' p θ‖ₑ) * ‖c.F a θ (G.phase.phase θ p)‖ₑ := by
        gcongr
        exact enorm_scale (h θ hθ)
    _ = _ := by ring

theorem absolute_add (hF : c.Symbol F) (hp : p.1 ∈ Icc 0 S)
    (h : ∀ θ ∈ c.cap, |F'' p θ| ≤ |F p θ| + |F' p θ|) :
    c.absolute a k F'' p ≤ c.absolute a k F p + c.absolute a k F' p := by
  obtain ⟨e⟩ := exists_frame G.slab
  have hm : AEMeasurable ((c.capData.operator e).size a k (fun p θ => (F p θ : ℂ)) p)
      (σ.restrict c.cap) := aemeasurable_restrict_of_measurable_subtype c.cap_measurable
    (measurable_section (Operator.size_borel (hF.complex e)) ⟨hp,mem_univ _⟩)
  rw [← c.absolute_eq e hp,← c.absolute_eq (F := F) e hp,← c.absolute_eq (F := F') e hp]
  refine (setLIntegral_mono' c.cap_measurable fun θ hθ => ?_).trans_eq (lintegral_add_left' hm _)
  have h1 : ‖((F'' p θ : ℝ) : ℂ)‖ₑ ≤ ‖((F p θ : ℝ) : ℂ)‖ₑ + ‖((F' p θ : ℝ) : ℂ)‖ₑ := by
    rw [real_enorm,real_enorm,real_enorm,Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs,
      Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h θ hθ)
  rw [Operator.size,Operator.size,Operator.size,← add_mul,← mul_add]
  gcongr

theorem signed_congr {e : SliceFrame G.slab} (h : ∀ θ ∈ c.cap, F p θ = F' p θ) :
    c.signed e a k F p = c.signed e a k F' p :=
  setIntegral_congr_fun c.cap_measurable fun θ hθ => by
    change _ • power k _ ((F p θ : ℝ) : ℂ) = _ • power k _ ((F' p θ : ℝ) : ℂ)
    rw [h θ hθ]

/-- A coefficient which does not depend on the angle comes out of the cap. -/
theorem signed_mul {e : SliceFrame G.slab} {y : ℝ} (h : ∀ θ ∈ c.cap, F p θ = y * F' p θ) :
    c.signed e a k F p = (y : ℂ) • c.signed e a k F' p := by
  refine (c.signed_congr (F' := fun p θ => y * F' p θ) h).trans ?_
  refine Eq.trans (integral_congr_ae (.of_forall fun θ => ?_)) (integral_smul (y : ℂ) _)
  have h1 : ((y * F' p θ : ℝ) : ℂ) = (y : ℂ) • ((F' p θ : ℝ) : ℂ) := Complex.ofReal_mul _ _
  exact (congrArg _ ((congrArg _ h1).trans (power_smul k _ (y : ℂ) _))).trans (smul_comm _ _ _)

/-- The cap is additive at the points of absolute convergence. -/
theorem signed_add {e : SliceFrame G.slab} (hF : c.Symbol F) (hF' : c.Symbol F')
    (hp : p.1 ∈ Icc 0 S) (h1 : c.absolute a k F p < ⊤) (h2 : c.absolute a k F' p < ⊤)
    (h : ∀ θ ∈ c.cap, F'' p θ = F p θ + F' p θ) :
    c.signed e a k F'' p = c.signed e a k F p + c.signed e a k F' p := by
  have hx : p ∈ c.slab := ⟨hp,mem_univ _⟩
  have i1 := (Operator.integrable_iff (o := c.capData.operator e) (a := a) (k := k)
    (hF.complex e) hx).mpr (by rwa [c.absolute_eq e hp])
  have i2 := (Operator.integrable_iff (o := c.capData.operator e) (a := a) (k := k)
    (hF'.complex e) hx).mpr (by rwa [c.absolute_eq e hp])
  refine (c.signed_congr (F' := fun p θ => F p θ + F' p θ) h).trans ?_
  refine Eq.trans (integral_congr_ae (.of_forall fun θ => ?_)) (integral_add i1 i2)
  change _ • power k _ ((F p θ + F' p θ : ℝ) : ℂ) =
    _ • power k _ ((F p θ : ℝ) : ℂ) + _ • power k _ ((F' p θ : ℝ) : ℂ)
  rw [Complex.ofReal_add,power_add,smul_add]

end Rules

section Bounds

theorem own_complex (F : ℝ × Space → Sphere → ℝ) :
    TransportCap.own c.capData.face c.cap q (fun p θ => (F p θ : ℂ)) = c.own q F :=
  congrArg (fun f => essSup f ((σ.restrict c.cap).prod volume)) (funext fun _ =>
    eLpNorm_congr_enorm_ae (.of_forall fun _ => real_enorm _))

/-- The coarea bound by the own norm for real symbols, `2 ≤ q < ∞`. -/
theorem own_bound (hF : c.Symbol F) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) (hq : 2 ≤ q) (hq' : q ≠ ⊤) :
    eLpNorm (c.absolute a k F) q G.V ≤ ENNReal.ofReal
      (64 * ((K * c.c) ^ k * c.Λ ^ (1 - 1 / q.toReal) * c.γ)) * c.own q F := by
  obtain ⟨e⟩ := exists_frame G.slab
  have hK : 0 ≤ (K * c.c) ^ k := pow_nonneg (mul_nonneg (zero_le_one.trans G.one_le) c.pos.le) _
  have hγ := c.γ_nonneg
  have hΛ := c.Λ_pos.le
  have h := (c.capData.faces e).own_bound (k := k) ha (hF.complex e) hq hq'
  rw [c.absolute_norm e]
  refine h.trans ?_
  have h1 : TransportCap.own c.capData.face (c.capData.operator e).cap q
      (fun p θ => (F p θ : ℂ)) = c.own q F := c.own_complex F
  rw [h1]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  change 64 * c.c * (K * c.c) ^ k * c.Λ ^ (1 - 1 / q.toReal) * c.γ ≤ _
  have h2 : 0 ≤ (K * c.c) ^ k * c.Λ ^ (1 - 1 / q.toReal) * c.γ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right c.le_one h2]

/-- The coarea bound by the norms at the angles of the cap for real symbols, `1 ≤ q ≤ ∞`. -/
theorem bulk_bound (hF : c.Symbol F) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) (hq : 1 ≤ q) {N : ℝ≥0∞}
    (hN : ∀ θ ∈ c.cap, eLpNorm (fun p => F p θ) q G.V ≤ N) : eLpNorm (c.absolute a k F) q G.V ≤
      ENNReal.ofReal (64 * ((K * c.c) ^ k * c.Λ * c.γ)) * N := by
  obtain ⟨e⟩ := exists_frame G.slab
  have hK : 0 ≤ (K * c.c) ^ k := pow_nonneg (mul_nonneg (zero_le_one.trans G.one_le) c.pos.le) _
  have hγ := c.γ_nonneg
  have hΛ := c.Λ_pos.le
  have h := (c.capData.faces e).bulk_bound (k := k) ha (hF.complex e) hq
  rw [c.absolute_norm e]
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (essSup_le_of_ae_le _ ?_))
  · change 64 * c.c * (K * c.c) ^ k * c.Λ * c.γ ≤ _
    have h2 : 0 ≤ (K * c.c) ^ k * c.Λ * c.γ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right c.le_one h2]
  · filter_upwards [ae_restrict_mem c.cap_measurable] with θ hθ
    exact (eLpNorm_congr_enorm_ae (.of_forall fun _ => real_enorm _)).trans_le (hN θ hθ)

/-- A finite bound in one of the norms gives absolute convergence almost everywhere. -/
theorem converges (hF : c.Symbol F) (hq : q ≠ 0) (h : eLpNorm (c.absolute a k F) q G.V ≠ ⊤) :
    ∀ᵐ p ∂G.V, c.absolute a k F p < ⊤ := by
  obtain ⟨e⟩ := exists_frame G.slab
  rw [c.absolute_norm e] at h
  filter_upwards [(c.capData.faces e).converges (hF.complex e) hq h,G.ae_slab] with p hp hs
  rwa [c.absolute_eq e hs] at hp

end Bounds

end Cap

end Curvature.TransportCap
