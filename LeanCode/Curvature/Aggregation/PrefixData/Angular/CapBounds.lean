import Curvature.Aggregation.PrefixData.Angular.Amplitudes

/-!
# The three norms of the caps on a selected prefix

For `st:fd147-3:rays`. For the symbols `1` and `b^v f_p` the caps `A_ν^k[G;h_a]` are bounded in
`L²(dV)`, in the centre norm with `dv dy` and in `L²(dμ_t)` at every time by
`4C_full(Kc_*)^k(1+k)²E_G γ_ν(h)`, where `C_full = √K C_a`. The factor four is the bound of the
radial multipliers, and `√K` compares `dv dy` with `dv dA₀`. The rows of the radial inputs of the
transport data follow for every base `A₀ ≥ K` and prefactor at least `4max(1,C_full)`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical Optical.AngularGeometry
open Optical.Buffer (AngularCap)
open Optical.NormalData (Event)
open TransportCap (Cap Localizer SliceFrame Transport rank)

/-- The three norms of the caps with the symbol `U`, for each of the four radial inputs, every rank
and every frame. The number `B` is `C_full` and `E` is the size of the symbol. -/
structure AmplitudeBounds {S K : ℝ} {G : Transport S K} (b : Cap G) (U : Event → Sphere → ℝ)
    (E B : ℝ) : Prop where
  bulk : ∀ (e : SliceFrame G.slab), ∀ a ∈ Icc (-2:ℤ) 1, ∀ k : ℕ,
    eLpNorm (b.signed e a k U) 2 G.V ≤
      ENNReal.ofReal (4 * B * (K * b.c) ^ k * (1 + k) ^ 2 * E * b.γ)
  centre : ∀ (e : SliceFrame G.slab), ∀ a ∈ Icc (-2:ℤ) 1, ∀ k : ℕ,
    b.R (b.signed e a k U) ≤ ENNReal.ofReal (4 * B * (K * b.c) ^ k * (1 + k) ^ 2 * E * b.γ)
  slices : ∀ (e : SliceFrame G.slab), ∀ a ∈ Icc (-2:ℤ) 1, ∀ k : ℕ, ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => b.signed e a k U (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) ≤
      ENNReal.ofReal (4 * B * (K * b.c) ^ k * (1 + k) ^ 2 * E * b.γ)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Optical.Buffer.Preparation p} {F : Buffer.CapChoices} {S h η I₀ cs K : ℝ}

/-- The spectral cap of a record at the frequency and the aperture of a transport cap. -/
theorem sameCap {G : Transport S K} {b : Cap G} (R : AngularCap P F S h η I₀ cs b.j)
    (hc : b.c = cs) : SameCap (R.spectral b.ν) b.toDatum := ⟨rfl,b.dyadic.symm,hc.symm⟩

namespace SameProduct

variable {G : Transport S K} {b : Cap G} {R : AngularCap P F S h η I₀ cs b.j}
    (hs : SameProduct G R) (hc : b.c = cs)
include hs hc

variable {U U' : Event → Sphere → ℝ} (hU : b.Symbol U)
    (hU' : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, U q θ = U' q θ)
    (hC : ∀ q : Event, q.1 ∈ Icc 0 S → Continuous (U' q))
    {Ca Cf B₀ Cr C₁ Kr E : ℝ} (hE : 0 ≤ E) (hCa : 1 ≤ Ca)
include hU hU' hC hE hCa

/-- The norms in `L²(dV)` and `L²(dμ_t)` from the fixed-time estimates. -/
theorem fixed_norms (h₀ : R.FixedEstimates Cf B₀) (hCf : Cf ≤ Ca) (hB : B₀ ≤ K)
    (hE' : ∀ f : (R.spectral b.ν).data,
      R.PowerBound Cf B₀ b.ν (R.family b.ν f) ‖f‖ U' E)
    (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => b.signed e a k U (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) +
      eLpNorm (b.signed e a k U) 2 G.V ≤
        ENNReal.ofReal (4 * (√K * Ca) * (K * b.c) ^ k * (1 + k) ^ 2 * E * b.γ) := by
  obtain ⟨f,hf,hn⟩ := (sameCap R hc).exists_class ha
  have hl {q : Event} (hq : q.1 ∈ Icc 0 S) :=
    hs.signed_length (sameCap R hc) ha hf hU hU' hq (hC q hq) k e
  have h₁ : eLpNorm (fun x => b.signed e a k U (t,x)) 2 (PhaseSlab.sliceVolume G.slab t) =
      eLpNorm (fun x => R.op b.ν (R.tensor b.ν k U') f (t,x)) 2
        (PhaseSlab.sliceVolume R.slab t) := by
    rw [hs.slices t]
    exact eLpNorm_congr_enorm_ae (.of_forall fun x => hl (q := (t,x)) ht)
  have h₂ : eLpNorm (b.signed e a k U) 2 G.V =
      eLpNorm (R.op b.ν (R.tensor b.ν k U') f) 2 (PhaseSlab.slabVolume R.slab) := by
    rw [← hs.volume]
    exact eLpNorm_congr_enorm_ae (G.ae_slab.mono fun q hq => hl hq)
  rw [h₁,h₂]
  refine (hE' f k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hK : 1 ≤ K := G.one_le
  have hs₁ : 1 ≤ √K := Real.one_le_sqrt.mpr hK
  have hcs : 0 ≤ cs := R.cs_mem.1.le
  have h₃ : Cf ≤ √K * Ca := hCf.trans (le_mul_of_one_le_left (zero_le_one.trans hCa) hs₁)
  have h₄ : (1 + (k:ℝ)) ≤ (1 + k) ^ 2 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    two_ne_zero
  have h₅ : 0 ≤ B₀ := zero_le_one.trans h₀.one_le_B₀
  have h₆ : 0 ≤ Cf := h₀.C_pos.le
  have hγ := b.γ_nonneg
  rw [hc]
  calc Cf * E * (B₀ * cs) ^ k * (1 + k) * ‖f‖
      ≤ (√K * Ca) * E * (K * cs) ^ k * (1 + k) ^ 2 * (4 * b.γ) := by gcongr
    _ = _ := by ring

/-- The centre norm with `dv dy` from a bound of the centre norm of the record. -/
theorem centre_norm (hCr : Cr ≤ Ca) (h₁ : 1 ≤ C₁) (hη : η ≤ 1) (hKr : 0 ≤ Kr)
    (hB : C₁ * Real.exp Kr ≤ K)
    (hE' : ∀ (f : (R.spectral b.ν).data) (k : ℕ),
      R.mixed b.ν 2 ⊤ (R.op b.ν (R.tensor b.ν k U') f) ≤
        ENNReal.ofReal (E * (Cr * (C₁ * cs * Real.exp (Kr * η)) ^ k * (1 + k) ^ 2 * ‖f‖)))
    (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) :
    b.R (b.signed e a k U) ≤
      ENNReal.ofReal (4 * (√K * Ca) * (K * b.c) ^ k * (1 + k) ^ 2 * E * b.γ) := by
  obtain ⟨f,hf,hn⟩ := (sameCap R hc).exists_class ha
  have h₂ : b.R (b.signed e a k U) = b.R (R.op b.ν (R.tensor b.ν k U') f) := by
    refine congrArg (eLpNorm · 2 _) (funext fun z => ?_)
    refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hs.signed_length (sameCap R hc) ha hf hU hU' (q := (G.chart b.ν).point (t,z)) ht
      (hC _ ht) k e
  rw [h₂]
  refine (hs.centre b.ν _ _).trans ((mul_le_mul_right (hE' f k) _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcs : 0 ≤ cs := R.cs_mem.1.le
  have hγ := b.γ_nonneg
  have h₃ : C₁ * cs * Real.exp (Kr * η) ≤ K * cs := by
    have h₄ : Real.exp (Kr * η) ≤ Real.exp Kr :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hKr hη)
    calc C₁ * cs * Real.exp (Kr * η) ≤ C₁ * cs * Real.exp Kr := by gcongr
      _ = C₁ * Real.exp Kr * cs := by ring
      _ ≤ K * cs := mul_le_mul_of_nonneg_right hB hcs
  have h₅ : 0 ≤ C₁ * cs * Real.exp (Kr * η) := by positivity
  have h₆ : 0 ≤ Ca := zero_le_one.trans hCa
  have h₇ : 0 ≤ K := zero_le_one.trans G.one_le
  rw [hc]
  calc √K * (E * (Cr * (C₁ * cs * Real.exp (Kr * η)) ^ k * (1 + k) ^ 2 * ‖f‖))
      ≤ √K * (E * (Ca * (K * cs) ^ k * (1 + k) ^ 2 * (4 * b.γ))) := by gcongr
    _ = _ := by ring

end SameProduct

/-! ### The symbols of a record -/

section Record

variable {G : Transport S K} {b : Cap G} {R : AngularCap P F S h η I₀ cs b.j}
    {Ca Cf B₀ Cr C₁ Kr : ℝ}

/-- The numbers `K`, `C_a` cover the bases and prefactors of the fixed-time and ray estimates of a
record at a size `η ≤ 1`. -/
structure Covers (R : AngularCap P F S h η I₀ cs b.j) (K Ca Cf B₀ Cr C₁ Kr : ℝ) : Prop where
  fixed : R.FixedEstimates Cf B₀
  rays : R.RayEstimates Cr C₁ Kr
  size : η ≤ 1
  one_le : 1 ≤ Ca
  prefactors : Cf ≤ Ca ∧ Cr ≤ Ca
  bases : B₀ ≤ K ∧ C₁ * Real.exp Kr ≤ K

variable (hs : SameProduct G R) (hc : b.c = cs) (H : Covers R K Ca Cf B₀ Cr C₁ Kr)
include hs hc H

/-- The three norms for the symbol one. -/
theorem Covers.one : AmplitudeBounds b (fun _ _ => 1) 1 (√K * Ca) := by
  have hU : b.Symbol fun _ _ => 1 := measurable_const
  have h₁ (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {t : ℝ}
      (ht : t ∈ Icc 0 S) :=
    hs.fixed_norms hc hU (U' := fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ => continuous_const)
      zero_le_one H.one_le H.fixed H.prefactors.1 H.bases.1
        (fun f => (H.fixed.bounds b.ν f).one) e ha k ht
  refine ⟨fun e a ha k => le_add_self.trans (h₁ e ha k (left_mem_Icc.mpr G.pos.le)),
    fun e a ha k => ?_,fun e a ha k t ht => le_self_add.trans (h₁ e ha k ht)⟩
  refine hs.centre_norm hc hU (U' := fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ => continuous_const)
    zero_le_one H.one_le H.prefactors.2 H.rays.one_le_C₁ H.size
      (zero_le_one.trans H.rays.one_le_Kr) H.bases.2 (fun f k => ?_) e ha k
  rw [one_mul]
  exact le_self_add.trans (H.rays.bounds b.ν f 0 F.zero_mem 0 k)

/-- The three norms for a symbol with the values of `b^a f_q`, for `a` in the list of the record. -/
theorem Covers.weight {x : ℝ} (hx : x ∈ F.powers) (r : ℕ) {U : Event → Sphere → ℝ}
    (hU : b.Symbol U) (hU' : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, U q θ = R.Ga x r q θ) :
    AmplitudeBounds b U (R.weight r) (√K * Ca) := by
  have hC (q : Event) (hq : q.1 ∈ Icc 0 S) : Continuous (R.Ga x r q) :=
    (R.symbols_continuous hq x r).2.1
  have hw := R.weight_pos r
  have h₁ (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {t : ℝ}
      (ht : t ∈ Icc 0 S) :=
    hs.fixed_norms hc hU hU' hC hw.le H.one_le H.fixed H.prefactors.1 H.bases.1
      (fun f => (H.fixed.bounds b.ν f).weight x hx r) e ha k ht
  refine ⟨fun e a ha k => le_add_self.trans (h₁ e ha k (left_mem_Icc.mpr G.pos.le)),
    fun e a ha k => ?_,fun e a ha k t ht => le_self_add.trans (h₁ e ha k ht)⟩
  refine hs.centre_norm hc hU hU' hC hw.le H.one_le H.prefactors.2 H.rays.one_le_C₁
    H.size (zero_le_one.trans H.rays.one_le_Kr) H.bases.2 (fun f k => ?_) e ha k
  have h₂ := le_add_self.trans (H.rays.bounds b.ν f x hx r k)
  rw [ENNReal.ofReal_mul hw.le]
  calc R.mixed b.ν 2 ⊤ (R.op b.ν (R.tensor b.ν k (R.Ga x r)) f)
      = ENNReal.ofReal (R.weight r) * (ENNReal.ofReal (R.weight r)⁻¹ *
          R.mixed b.ν 2 ⊤ (R.op b.ν (R.tensor b.ν k (R.Ga x r)) f)) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hw.le,mul_inv_cancel₀ hw.ne',ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := mul_le_mul_right h₂ _

end Record
end Curvature.Aggregation.PrefixData
