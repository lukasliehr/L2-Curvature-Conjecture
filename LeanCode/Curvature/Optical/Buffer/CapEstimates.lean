import Curvature.Optical.Buffer.CapFamilies

/-!
# Fixed-time, bulk and centre-ray cap estimates

Definitions `st:fd115-2:fixed-estimates` and `st:fd115-2:ray-estimates`. The constants `C,B₀` and
`C,C₁,K_ray` are parameters of the statements, so that they do not depend on `p,k`, the centre or
the input. The estimates are stated for a family `a ↦ A_a` of integrals and a number `N` in place of
the norm of the input. They pass to bounded spectral multipliers and to every cap system with the
same `j,c_*`, and an additional factor `|w|²` costs `3√3(B₀c_*)²`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Aggregation (CapConstants CapSystem)
open Aggregation.Spectral (annulus)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (SpectralCap sliceVolume slabVolume size complexDu)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- A family of integrals `a ↦ A_a` over the slab, for amplitudes in any complex normed space. -/
abbrev CapFamily : Type 1 := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V],
  (ℝ × Space → Sphere → V) → ℝ × Space → V

namespace AngularCap

variable {P : Preparation p₀} {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    (D : AngularCap P F S h η I₀ cs j)

/-- The integrals `A_a h` of a supported input at the centre ν. -/
def family (ν : Sphere) (f : (D.spectral ν).data) : CapFamily := fun _ _ _ a => D.op ν a f

/-- The integrals `A^ν_a h = A_a(η_ν h)` of a cap system. -/
def systemFamily {κ : CapConstants} (K : CapSystem κ j) (ν : Sphere) (f : Space → ℂ) : CapFamily :=
  fun _ _ _ a => K.op D.phase a ν f

/-! ### Definitions -/

/-- The bound `‖A_{Uw^{⊗k}}(t)h‖_{2,t} + ‖A_{Uw^{⊗k}}h‖_{L²(dV)} ≤ C E_U (B₀c_*)^k(1+k) N` for all
`k` and all times. -/
def PowerBound (C B₀ : ℝ) (ν : Sphere) (T : CapFamily) (N : ℝ) (U : ℝ × Space → Sphere → ℝ)
    (EU : ℝ) : Prop :=
  ∀ k : ℕ, ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => T _ (D.tensor ν k U) (t,x)) 2 (sliceVolume D.slab t) +
      eLpNorm (T _ (D.tensor ν k U)) 2 (slabVolume D.slab) ≤
        ENNReal.ofReal (C * EU * (B₀*cs)^k * (1+k) * N)

/-- The estimates of Definition `st:fd115-2:fixed-estimates` at the centre ν for the integrals `T`,
with `N` in place of `‖h‖₂`. -/
structure FixedBounds (C B₀ : ℝ) (ν : Sphere) (T : CapFamily) (N : ℝ) : Prop where
  /-- `‖A_c h‖_{L²(dV)} ≤ Cη‖h‖₂`. -/
  bulk : eLpNorm (T ℂ fun p θ => (PhaseSlab.amplitude D.phase p θ : ℂ)) 2 (slabVolume D.slab) ≤
    ENNReal.ofReal (C*η*N)
  /-- `sup_t (‖A_1(t)h‖_{2,t} + ‖A_{du}(t)h‖_{2,t}) ≤ C‖h‖₂`, with the observer length of `du`. -/
  slices : (⨆ t ∈ Icc 0 S, (eLpNorm (fun x => T ℂ (fun _ _ => 1) (t,x)) 2 (sliceVolume D.slab t) +
    eLpNorm (fun x => size D.slab (t,x) (T _ (complexDu D.phase) (t,x))) 2
      (sliceVolume D.slab t))) ≤ ENNReal.ofReal (C*N)
  /-- The amplitudes `U = 1`, `U = b⁻¹` and `U = G_a` for `a ∈ 𝓕`, `p ∈ ℕ₀`. -/
  one : D.PowerBound C B₀ ν T N (fun _ _ => 1) 1
  lapse : D.PowerBound C B₀ ν T N (fun p θ => (D.b p θ)⁻¹) 1
  weight : ∀ a ∈ F.powers, ∀ q : ℕ, D.PowerBound C B₀ ν T N (D.Ga a q) (D.weight q)

/-- Definition `st:fd115-2:fixed-estimates` with the constant `C > 0`, common to the list `𝓕`, and
the tensor base `B₀ ≥ 1`, for every centre and every supported input. -/
structure FixedEstimates (C B₀ : ℝ) : Prop where
  C_pos : 0 < C
  one_le_B₀ : 1 ≤ B₀
  bounds : ∀ (ν : Sphere) (f : (D.spectral ν).data), D.FixedBounds C B₀ ν (D.family ν f) ‖f‖

/-- The estimates of Definition `st:fd115-2:ray-estimates` at the centre ν for the integrals `T`,
with `N` in place of `‖h‖₂`. The norms are `L²_z L^∞_t` along the rays of the centre. -/
def RayBounds (C C₁ Kr : ℝ) (ν : Sphere) (T : CapFamily) (N : ℝ) : Prop :=
  ∀ a ∈ F.powers, ∀ q k : ℕ,
    D.mixed ν 2 ⊤ (T _ (D.tensor ν k fun _ _ => 1)) +
      ENNReal.ofReal (D.weight q)⁻¹ * D.mixed ν 2 ⊤ (T _ (D.tensor ν k (D.Ga a q))) ≤
        ENNReal.ofReal (C * (C₁*cs*Real.exp (Kr*η))^k * (1+k)^2 * N)

/-- Definition `st:fd115-2:ray-estimates` with the constants `C > 0` and `C₁,K_ray ≥ 1`, common to
the list `𝓕`, for every centre and every supported input. -/
structure RayEstimates (C C₁ Kr : ℝ) : Prop where
  C_pos : 0 < C
  one_le_C₁ : 1 ≤ C₁
  one_le_Kr : 1 ≤ Kr
  bounds : ∀ (ν : Sphere) (f : (D.spectral ν).data), D.RayBounds C C₁ Kr ν (D.family ν f) ‖f‖

variable {D} {C C' B₀ C₁ Kr N N' : ℝ} {ν : Sphere} {T T' : CapFamily}

/-! ### The amplitudes are continuous in the angle -/

section Amplitudes

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

theorem tensor_continuous (ν : Sphere) (k : ℕ) {U : ℝ × Space → Sphere → ℝ}
    (hU : Continuous (U p)) : Continuous (D.tensor ν k U p) := by
  have h1 : Continuous fun θ => (U p θ,D.w ν p θ) := hU.prodMk (D.w_smooth hp ν).continuous
  have h2 : Continuous fun q : ℝ × Space =>
      TransportCap.power k (D.components p q.2) ((q.1 : ℝ) : ℂ) :=
    (D.tensor_polynomial (p := p) k).continuous
  have he : D.tensor ν k U p =
      (fun q : ℝ × Space => TransportCap.power k (D.components p q.2) ((q.1 : ℝ) : ℂ)) ∘
        fun θ => (U p θ,D.w ν p θ) := rfl
  rw [he]
  exact h2.comp h1

theorem amplitude_continuous :
    Continuous fun θ => (PhaseSlab.amplitude D.phase p θ : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun θ =>
    (PhaseSlab.joint_angle (PhaseSlab.joint_amplitude D.phase) hp (mem_univ θ)).continuousAt)

theorem complexDu_continuous : Continuous (complexDu D.phase p) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 1 => ℝ × Space) ℝ ℂ
    Complex.ofRealCLM).continuous.comp
      (AngularGeometry.one.continuous.comp (PhaseSlab.du_continuous (P := D.phase) hp))

end Amplitudes

/-! ### Transfer to other families -/

/-- Two families agree if they have the same values on the slab for amplitudes which are continuous
in the angle. -/
def Agree (_ : AngularCap P F S h η I₀ cs j) (T T' : CapFamily) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (a : ℝ × Space → Sphere → V), (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (a p)) →
      ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → T' V a p = T V a p

theorem Agree.slice (hT : D.Agree T T') {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {a : ℝ × Space → Sphere → V}
    (ha : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (a p)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (fun x => T' V a (t,x)) = fun x => T V a (t,x) := funext fun x => hT V a ha (t,x) ht

theorem Agree.bulk (hT : D.Agree T T') {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {a : ℝ × Space → Sphere → V}
    (ha : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (a p)) :
    eLpNorm (T' V a) 2 (slabVolume D.slab) = eLpNorm (T V a) 2 (slabVolume D.slab) :=
  eLpNorm_congr_ae ((PhaseSlab.slabVolume_carrier D.slab).mono fun p hp => hT V a ha p hp)

theorem Agree.rays (hT : D.Agree T T') {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {a : ℝ × Space → Sphere → V}
    (ha : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (a p)) (q r : ℝ≥0∞) :
    D.mixed ν q r (T' V a) = D.mixed ν q r (T V a) := by
  have h1 (z : ℝ × Space) : eLpNorm (fun t => T' V a (D.rayPoint ν z.2 t)) r
      (volume.restrict (Icc 0 S)) = eLpNorm (fun t => T V a (D.rayPoint ν z.2 t)) r
        (volume.restrict (Icc 0 S)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hT V a ha _ ht
  exact congrArg (fun f => eLpNorm f q (D.rayMeasure ν)) (funext h1)

theorem PowerBound.transfer {U : ℝ × Space → Sphere → ℝ} {EU : ℝ}
    (H : D.PowerBound C B₀ ν T N U EU) (hT : D.Agree T T')
    (hU : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (U p)) (h0 : 0 ≤ C) (hB : 0 ≤ B₀)
    (hE : 0 ≤ EU) (hN : 0 ≤ N) (hC : C ≤ C') (hN' : N ≤ N') : D.PowerBound C' B₀ ν T' N' U EU :=
  fun k t ht => by
    have hc := D.cs_mem.1.le
    have h5 := h0.trans hC
    have ha : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (D.tensor ν k U p) :=
      fun p hp => tensor_continuous hp ν k (hU p hp)
    rw [hT.slice ha ht,hT.bulk ha]
    refine (H k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

/-- The estimates depend only on the values of the integrals on the slab, and they are monotone in
the constant and in `N`. In particular one constant serves a finite list of powers. -/
theorem FixedBounds.transfer (H : D.FixedBounds C B₀ ν T N) (hT : D.Agree T T') (h0 : 0 ≤ C)
    (hB : 0 ≤ B₀) (hN : 0 ≤ N) (hC : C ≤ C') (hN' : N ≤ N') : D.FixedBounds C' B₀ ν T' N' where
  bulk := by
    have hη := D.η_pos.le
    have h5 := h0.trans hC
    rw [hT.bulk fun p hp => amplitude_continuous hp]
    refine H.bulk.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  slices := by
    refine (iSup₂_le fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hC hN' hN (h0.trans hC)))
    have h1 : (fun x => size D.slab (t,x) (T' _ (complexDu D.phase) (t,x))) =
        fun x => size D.slab (t,x) (T _ (complexDu D.phase) (t,x)) :=
      funext fun x => congrArg _ (hT _ _ (fun p hp => complexDu_continuous hp) (t,x) ht)
    rw [hT.slice (fun p _ => continuous_const) ht,h1]
    exact (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      eLpNorm (fun x => T ℂ (fun _ _ => 1) (t,x)) 2 (sliceVolume D.slab t) +
        eLpNorm (fun x => size D.slab (t,x) (T _ (complexDu D.phase) (t,x))) 2
          (sliceVolume D.slab t)) t ht).trans H.slices
  one := H.one.transfer hT (fun _ _ => continuous_const) h0 hB zero_le_one hN hC hN'
  lapse := H.lapse.transfer hT (fun p hp => (D.symbols_continuous hp 0 0).2.2) h0 hB zero_le_one
    hN hC hN'
  weight a ha q := (H.weight a ha q).transfer hT (fun p hp => (D.symbols_continuous hp a q).2.1)
    h0 hB (D.weight_pos q).le hN hC hN'

theorem RayBounds.transfer (H : D.RayBounds C C₁ Kr ν T N) (hT : D.Agree T T') (h0 : 0 ≤ C)
    (h1 : 0 ≤ C₁) (hN : 0 ≤ N) (hC : C ≤ C') (hN' : N ≤ N') : D.RayBounds C' C₁ Kr ν T' N' :=
  fun a ha q k => by
    have hc := D.cs_mem.1.le
    have h5 := h0.trans hC
    rw [hT.rays fun p hp => tensor_continuous hp ν k continuous_const,
      hT.rays fun p hp => tensor_continuous hp ν k (D.symbols_continuous hp a q).2.1]
    refine (H a ha q k).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

/-! ### Spectral multipliers -/

theorem Agree.refl (T : CapFamily) : D.Agree T T := fun _ _ _ _ _ _ _ _ => rfl

/-- Replacing the input `h` by `mh`, for a Borel multiplier which is bounded by `s` on the annular
cap and extended by zero off it, costs a factor `s`. -/
theorem FixedEstimates.multiplier (H : D.FixedEstimates C B₀) (ν : Sphere)
    (f : (D.spectral ν).data) {m : Space → ℂ}
    (hm : Measurable ((D.spectral ν).spectrum.restrict m)) {s : ℝ}
    (hs : ∀ ξ ∈ (D.spectral ν).spectrum, ‖m ξ‖ ≤ s) : ∃ k : (D.spectral ν).data,
      ((k : Lp ℂ 2 (MeasureTheory.volume : Measure Space)) : Space → ℂ) =ᵐ[MeasureTheory.volume]
        (fun ξ => (D.spectral ν).spectrum.indicator m ξ *
          (f : Lp ℂ 2 (MeasureTheory.volume : Measure Space)) ξ) ∧
      D.FixedBounds C B₀ ν (D.family ν k) (s * ‖f‖) := by
  obtain ⟨k,hk,hn⟩ := (D.spectral ν).exists_multiple hm hs f
  exact ⟨k,hk,(H.bounds ν k).transfer (Agree.refl _) H.C_pos.le (zero_le_one.trans H.one_le_B₀)
    (norm_nonneg _) le_rfl hn⟩

theorem RayEstimates.multiplier (H : D.RayEstimates C C₁ Kr) (ν : Sphere)
    (f : (D.spectral ν).data) {m : Space → ℂ}
    (hm : Measurable ((D.spectral ν).spectrum.restrict m)) {s : ℝ}
    (hs : ∀ ξ ∈ (D.spectral ν).spectrum, ‖m ξ‖ ≤ s) : ∃ k : (D.spectral ν).data,
      ((k : Lp ℂ 2 (MeasureTheory.volume : Measure Space)) : Space → ℂ) =ᵐ[MeasureTheory.volume]
        (fun ξ => (D.spectral ν).spectrum.indicator m ξ *
          (f : Lp ℂ 2 (MeasureTheory.volume : Measure Space)) ξ) ∧
      D.RayBounds C C₁ Kr ν (D.family ν k) (s * ‖f‖) := by
  obtain ⟨k,hk,hn⟩ := (D.spectral ν).exists_multiple hm hs f
  exact ⟨k,hk,(H.bounds ν k).transfer (Agree.refl _) H.C_pos.le (zero_le_one.trans H.one_le_C₁)
    (norm_nonneg _) le_rfl hn⟩

/-! ### An additional factor `|w|²` -/

/-- A continuous linear map of the fibre commutes with the cap integrals. -/
theorem op_map {V X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (T : V →L[ℂ] X) (ν : Sphere)
    (f : (D.spectral ν).data) {a : ℝ × Space → Sphere → V} {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
    (ha : Continuous (a p)) :
    T (D.op ν a f p) = D.op ν (fun p θ => T (a p θ)) f p := by
  obtain ⟨g,hg⟩ := (D.spectral ν).exists_representative f
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  have hφ : Measurable fun θ : Sphere => D.u (p.1,p.2,θ) :=
    (PhaseSlab.phase_borel D.phase).of_uncurry_left
      (x := (⟨p,hp,mem_univ _⟩ : ↥(PhaseSlab.space (Time.Domain.closedInterval D.pos) Space)))
  rw [op,op,hg.operator_eq,hg.operator_eq]
  exact hg.integral_map hφ ha.stronglyMeasurable.aestronglyMeasurable
    (fun θ _ => hC θ (mem_univ θ)) T

variable (D) in
/-- The amplitude `U|w|²`. -/
def squareWeight (ν : Sphere) (U : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  D.slab.length p (D.w ν p θ) ^ 2 * U p θ

/-- The integral of `U|w|² w^{⊗k}` is a contraction of the one of `U w^{⊗(k+2)}`. -/
theorem op_square (ν : Sphere) (k : ℕ) (f : (D.spectral ν).data) {U : ℝ × Space → Sphere → ℝ}
    {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (hU : Continuous (U p)) :
    D.op ν (D.tensor ν k (D.squareWeight ν U)) f p =
      contractPair k (D.op ν (D.tensor ν (k+2) U) f p) := by
  rw [op_map (contractPair k) ν f hp (tensor_continuous hp ν (k+2) hU),op,op]
  have h1 : D.tensor ν k (D.squareWeight ν U) p =
      fun θ => contractPair k (D.tensor ν (k+2) U p θ) := funext fun θ => by
    rw [tensor,tensor,contractPair_power,D.components_norm hp,squareWeight,Complex.ofReal_mul]
  rw [h1]

/-- An additional factor `|w|²` costs at most `3√3(B₀c_*)²`. -/
theorem PowerBound.square {f : (D.spectral ν).data} {U : ℝ × Space → Sphere → ℝ} {EU : ℝ}
    (H : D.PowerBound C B₀ ν (D.family ν f) N U EU)
    (hU : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → Continuous (U p)) (h0 : 0 ≤ C) (hB : 0 ≤ B₀)
    (hE : 0 ≤ EU) (hN : 0 ≤ N) :
    D.PowerBound (3*√3*(B₀*cs)^2 * C) B₀ ν (D.family ν f) N (D.squareWeight ν U) EU :=
  fun k t ht => by
    have hc := D.cs_mem.1.le
    have h1 : eLpNorm (fun x => D.op ν (D.tensor ν k (D.squareWeight ν U)) f (t,x)) 2
        (sliceVolume D.slab t) ≤ ENNReal.ofReal √3 *
          eLpNorm (fun x => D.op ν (D.tensor ν (k+2) U) f (t,x)) 2 (sliceVolume D.slab t) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
      rw [op_square ν k f (p := (t,x)) ht (hU (t,x) ht)]
      exact contractPair_norm k _
    have h2 : eLpNorm (D.op ν (D.tensor ν k (D.squareWeight ν U)) f) 2 (slabVolume D.slab) ≤
        ENNReal.ofReal √3 * eLpNorm (D.op ν (D.tensor ν (k+2) U) f) 2 (slabVolume D.slab) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
      filter_upwards [PhaseSlab.slabVolume_carrier D.slab] with p hp
      rw [op_square ν k f hp (hU p hp)]
      exact contractPair_norm k _
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add]
    refine (mul_le_mul_right (H (k+2) t ht) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (1 + ((k+2 : ℕ) : ℝ)) ≤ 3 * (1 + (k:ℝ)) := by
      push_cast
      linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h4 : 0 ≤ √3 * (C * EU * (B₀*cs)^(k+2)) * N := by positivity
    calc √3 * (C * EU * (B₀*cs)^(k+2) * (1 + ((k+2 : ℕ) : ℝ)) * N)
        = √3 * (C * EU * (B₀*cs)^(k+2)) * N * (1 + ((k+2 : ℕ) : ℝ)) := by ring
      _ ≤ √3 * (C * EU * (B₀*cs)^(k+2)) * N * (3 * (1 + (k:ℝ))) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = 3*√3*(B₀*cs)^2 * C * EU * (B₀*cs)^k * (1+k) * N := by ring

/-- The bounds with an additional factor `|w|²` for `U = 1`, `U = b⁻¹` and `U = G_a`. -/
structure SquareBounds (D : AngularCap P F S h η I₀ cs j) (C B₀ : ℝ) (ν : Sphere) (T : CapFamily)
    (N : ℝ) : Prop where
  one : D.PowerBound (3*√3*(B₀*cs)^2 * C) B₀ ν T N (D.squareWeight ν fun _ _ => 1) 1
  lapse : D.PowerBound (3*√3*(B₀*cs)^2 * C) B₀ ν T N (D.squareWeight ν fun p θ => (D.b p θ)⁻¹) 1
  weight : ∀ a ∈ F.powers, ∀ q : ℕ, D.PowerBound (3*√3*(B₀*cs)^2 * C) B₀ ν T N
    (D.squareWeight ν (D.Ga a q)) (D.weight q)

theorem FixedEstimates.square (H : D.FixedEstimates C B₀) (ν : Sphere)
    (f : (D.spectral ν).data) : D.SquareBounds C B₀ ν (D.family ν f) ‖f‖ :=
  have h1 := H.bounds ν f
  have h2 := zero_le_one.trans H.one_le_B₀
  ⟨h1.one.square (fun _ _ => continuous_const) H.C_pos.le h2 zero_le_one (norm_nonneg _),
    h1.lapse.square (fun _ hp => (D.symbols_continuous hp 0 0).2.2) H.C_pos.le h2 zero_le_one
      (norm_nonneg _),
    fun a ha q => (h1.weight a ha q).square (fun _ hp => (D.symbols_continuous hp a q).2.1)
      H.C_pos.le h2 (D.weight_pos q).le (norm_nonneg _)⟩

end AngularCap
end Curvature.Optical.Buffer
