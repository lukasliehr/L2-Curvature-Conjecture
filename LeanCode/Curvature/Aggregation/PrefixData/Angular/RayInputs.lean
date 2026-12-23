import Curvature.Aggregation.PrefixData.Angular.CapBounds
import Curvature.Aggregation.PrefixData.Angular.Split

/-!
# The radial inputs of the transport data on the signed prefixes

For `st:fd147-3:rays`. A signed prefix formed from a datum of `D₁` and the record at the frequency
of a cap have the same product and phase. So the caps with the symbols `1` and `b^v f_p`,
`v = -4,…,3`, have the three norms with `C_full = √K C_a`. These contain the rows of the radial
inputs of the transport data with the base `A₀ ≥ K` and a prefactor of at least `4max(1,C_full)`,
since `(1+k)² ≤ (1+k)⁴`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (AngularCap SamePhase)
open Optical.NormalData (Event Sign minus)
open Optical.PhaseSlab (OpticalSlab)
open Strategy.Provisional
open TransportCap (Cap Localizer SliceFrame Transport rank)

/-! ### The rows of the radial inputs -/

section Rows

variable {S K Ksh : ℝ} {G : Transport S K} {b : Cap G} {m : Localizer Ksh} {A₀ C₀ B : ℝ}

/-- The product `b^v f_r` is a Borel symbol. -/
theorem symbol_weight (b : Cap G) (m : Localizer Ksh) (v : ℤ) (r : ℕ) :
    b.Symbol fun q θ => G.b q θ ^ v * G.symbol m r q θ := by
  have h₁ : b.Symbol fun q θ => G.b q θ ^ (v:ℝ) * (m.χ₀ q.2 * G.tau q θ * (G.b q θ - 1) ^ r) :=
    (Measurable.pow_const b.symbol_b (v:ℝ)).mul (((b.symbol_cut m).mul b.symbol_tau).mul
      ((Measurable.sub_const b.symbol_b 1).pow_const r))
  refine h₁.congr fun q _ θ _ => ?_
  rw [Real.rpow_intCast]
  rfl

/-- The numbers of the radial inputs bound those of the three norms. -/
theorem rank_ge (b : Cap G) (hA : K ≤ A₀) (hC : 4 * max 1 B ≤ C₀) (hB : 0 ≤ B) {E : ℝ}
    (hE : 0 ≤ E) (k : ℕ) : 4 * B * (K * b.c) ^ k * (1 + k) ^ 2 * E * b.γ ≤
      rank A₀ C₀ b.c k * E * b.γ := by
  have h₁ : 0 ≤ K := zero_le_one.trans G.one_le
  have h₂ : 4 * B ≤ C₀ := le_trans (by gcongr; exact le_max_right _ _) hC
  have h₃ := b.pos.le
  have h₄ := b.γ_nonneg
  have h₅ : (1:ℝ) ≤ 1 + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₆ : (1 + (k:ℝ)) ^ 2 ≤ (1 + k) ^ 4 := pow_le_pow_right₀ h₅ (by norm_num)
  have h₇ : 0 ≤ C₀ := (mul_nonneg zero_le_four hB).trans h₂
  have h₈ : 0 ≤ A₀ := h₁.trans hA
  rw [rank]
  gcongr

/-- **The radial inputs.** They follow from the centre and bulk norms of the caps for `1` and for
all products `b^v f_r`, `v = -4,…,3`. -/
theorem rayInput (hA : K ≤ A₀) (hC : 4 * max 1 B ≤ C₀) (hB : 0 ≤ B)
    (h₁ : AmplitudeBounds b (fun _ _ => 1) 1 B)
    (h₂ : ∀ v ∈ Icc (-4:ℤ) 3, ∀ r, AmplitudeBounds b
      (fun q θ => G.b q θ ^ v * G.symbol m r q θ) (m.ε * (1/64) ^ r) B) : b.RayInput m A₀ C₀ := by
  have hz : (0:ℤ) ∈ Icc (-4:ℤ) 3 := ⟨by norm_num,by norm_num⟩
  have hε (r : ℕ) : 0 ≤ m.ε * (1/64) ^ r := mul_nonneg m.pos.le (by positivity)
  have e (r : ℕ) : (fun q θ => G.b q θ ^ (0:ℤ) * G.symbol m r q θ) = G.symbol m r :=
    funext fun q => funext fun θ => by rw [zpow_zero,one_mul]
  have e₀ : G.symbol m 0 = fun q θ => m.χ₀ q.2 * G.tau q θ :=
    funext fun q => funext fun θ => by rw [Transport.symbol,pow_zero,mul_one]
  have h₃ (e' : SliceFrame G.slab) (a : ℤ) (ha : a ∈ Icc (-2:ℤ) 1) (k r : ℕ) :
      b.R (b.signed e' a k (G.symbol m r)) ≤
        ENNReal.ofReal (rank A₀ C₀ b.c k * (m.ε * (1/64) ^ r) * b.γ) := by
    have h := (h₂ 0 hz r).centre e' a ha k
    rw [e r] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (rank_ge b hA hC hB (hε r) k))
  refine ⟨G.one_le.trans hA,?_,fun e' a ha k => ?_,fun e' a ha k => ?_,h₃,
    fun e' a ha k r v hv => ?_⟩
  · have h₄ := le_max_left 1 B
    linarith
  · refine (h₁.centre e' a ha k).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (rank_ge b hA hC hB zero_le_one k).trans_eq (by rw [mul_one])
  · have h := h₃ e' a ha k 0
    rw [e₀,pow_zero,mul_one] at h
    exact h
  · exact ((h₂ v hv r).bulk e' a ha k).trans
      (ENNReal.ofReal_le_ofReal (rank_ge b hA hC hB (hε r) k))

end Rows

/-! ### The signed prefixes and the records -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}

namespace Base.IsSigned

variable {K : ℝ} {hK : 1 ≤ K} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η}
    (hZ : X.IsSigned D.labels.toLabelCharts hK κ.system σ Z)
include hZ

/-- A signed prefix and a record on the product with `u_-` have the same product. -/
theorem sameProduct {P : Optical.Buffer.Preparation p} {F : Buffer.CapChoices} {h η I₀ cs : ℝ}
    {j : ℕ} (R : AngularCap P F X.S h η I₀ cs j)
    (hR : R.toOpticalSlab = (D.uniform.buffer minus).toOpticalSlab) :
    SameProduct Z.transport R := by
  have h₁ : ∀ Q : OpticalSlab X.S Space, R.toOpticalSlab = Q → SamePhase Q.phase R.phase := by
    rintro _ rfl
    exact ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ _ => rfl⟩
  have h₂ : SamePhase X.phase R.phase := h₁ _ hR
  have h₃ := hZ.same
  refine ⟨⟨⟨fun q hq => (h₃.slab.lapse q hq).trans (h₂.slab.lapse q hq),fun t ht =>
    (h₃.slab.slices t ht).trans (h₂.slab.slices t ht)⟩,fun t ht x θ =>
      (h₃.phase t ht x θ).trans (h₂.phase t ht x θ)⟩,fun t => ?_,?_,fun θ W _ H =>
        hZ.chart_norm R hR θ H⟩
  · exact (congrArg (fun T : TransportedDatum X.S => PhaseSlab.sliceVolume T.slab t)
      hZ.datum).trans (congrArg (fun Q : OpticalSlab X.S Space =>
        PhaseSlab.sliceVolume Q.slab t) hR).symm
  · exact hZ.volume_eq.trans (congrArg (fun Q : OpticalSlab X.S Space =>
      PhaseSlab.slabVolume Q.slab) hR).symm

/-- **The amplitudes on the centre rays.** The three norms for the symbols `1` and `b^v f_r`,
`v = -4,…,3`, on every cap of the aperture `c_*` over a signed prefix, with `C_full = √K C_a`. -/
theorem amplitudes (T : Recorded X D κ) {Ksh Ca : ℝ} (h₁ : 1 ≤ Ksh)
    (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh)
    (hb : 2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ K)
    (hC : max 1 (max C.tests.fixed C.tests.ray) ≤ Ca) (b : Cap Z.transport)
    (hc : b.c = κ.caps.c) : AmplitudeBounds b (fun _ _ => 1) 1 (√K * Ca) ∧
      ∀ v ∈ Icc (-4:ℤ) 3, ∀ r, AmplitudeBounds b (fun q θ => Z.transport.b q θ ^ v *
        Z.transport.symbol (Z.localizerAt h₁ hχ) r q θ)
          ((Z.localizerAt h₁ hχ).ε * (1/64) ^ r) (√K * Ca) := by
  obtain ⟨h,T⟩ := T
  obtain ⟨R,hR,E⟩ := T b.j
  have hs := hZ.sameProduct R hR
  have h₂ := le_max_left C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr)
  have h₃ := le_max_right C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr)
  have h₄ := E.fixed.one_le_B₀
  have h₅ : 0 < C.tests.C₁ * Real.exp C.tests.Kr :=
    mul_pos (zero_lt_one.trans_le C.tests.one_le_C₁) (Real.exp_pos _)
  have H : Covers R K Ca C.tests.fixed C.tests.B₀ C.tests.ray C.tests.C₁ C.tests.Kr := {
    fixed := E.fixed
    rays := E.rays
    size := Z.size.2.trans (by norm_num)
    one_le := (le_max_left _ _).trans hC
    prefactors := max_le_iff.mp ((le_max_right _ _).trans hC)
    bases := ⟨by linarith,by linarith⟩ }
  refine ⟨H.one hs hc,fun v hv r => ?_⟩
  have hv' : (v:ℝ) ∈ C.tests.powers := (C.restricted_spec.1.1 _).mpr ⟨v,hv,rfl⟩
  have e : (Z.localizerAt h₁ hχ).ε * (1/64) ^ r = R.weight r := by
    change X.record.q.η * (1/64) ^ r = X.record.q.η / 64 ^ r
    rw [one_div,inv_pow]
    rfl
  rw [e]
  refine H.weight hs hc hv' r (symbol_weight b _ v r) fun q hq θ => ?_
  have hι : C.assembly.toPreparation.ι = C.χ₀ := C.assembly_eq.2.1
  have e₁ : Z.transport.b q θ = R.b q θ := hs.phase.b hq θ
  have e₂ : Z.transport.tau q θ = PhaseSlab.tau R.phase q θ := hs.phase.tau hq θ
  change Z.transport.b q θ ^ v * (C.χ₀ q.2 * Z.transport.tau q θ * (Z.transport.b q θ - 1) ^ r) =
    R.b q θ ^ (v:ℝ) * (C.assembly.toPreparation.ι q.2 * PhaseSlab.tau R.phase q θ *
      (R.b q θ - 1) ^ r)
  rw [Real.rpow_intCast,hι,e₁,e₂]

end Base.IsSigned
end Curvature.Aggregation.PrefixData
