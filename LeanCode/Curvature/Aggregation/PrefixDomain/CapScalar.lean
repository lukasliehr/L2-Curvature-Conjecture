import Curvature.Aggregation.PrefixData.Angular.CentreRays
import Curvature.Aggregation.PrefixDomain.Supply

/-!
# The lapse row and the scalar bounds of the individual caps

Lemma `st:fd147-3:domain`, the first two records of an individual cap in the products. The caps of
the charted slab and of the transport record have the same centre, weight, datum and increments, so
their components are equal for every real symbol. The volume, ray and slice norms of the cap record
for `b^vf_r`, `v = -4,…,3`, are thus the ones of `st:fm137-1:physical-cap-input` and
`st:fm144-1:scalar-cap-input`, also at the two time faces. The base is `A ≥ K` and the prefactor
at least eight times the one of the cap record.
-/

open MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.CapChoice

open Angular (Space Sphere)
open CapInputs (ChordCap SingleConstants)
open Optical
open Optical.NormalData (Event)
open PrefixData (AmplitudeBounds CapRecord rank_ge)
open TransportCap (SliceFrame rank)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {Z : SignedPrefix C S η}
    (s : CapChoice Z) {K Ksh lo hi : ℝ} (I : Z.LabelInterval lo hi) (h₁ : 1 ≤ Ksh)
    (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) (hK : Z.ComparedAt K) (h₀ : 1 ≤ K) (hc : s.Chord K)

/-- The caps of the charted slab for a real symbol are those of the transport record. -/
theorem signed_eq (e : SliceFrame Z.datum.slab) (a : ℤ) (k : ℕ) (F : Event → Sphere → ℝ) :
    (s.chordCap h₀ hc).signed e a k (fun q θ => ((F q θ : ℝ) : ℂ)) =
      (s.transportCap hK hc).signed e a k F := rfl

/-- The weighted symbols `b^vf_r` are those of the transport record. -/
theorem weighted_eq (v : ℤ) : (I.symbol s.r).weighted v = fun q θ =>
    (((Z.transportAt hK).b q θ ^ v *
      (Z.transportAt hK).symbol (Z.localizerAt h₁ hχ) s.r q θ : ℝ) : ℂ) := rfl

variable {s I h₁ hχ hK h₀ hc} {Xo Yo : Event → Sphere → Tensor Space 0 2} {Ca A₀ C₀ : ℝ}
    (H : CapRecord (s.transportCap hK hc) (Z.localizerAt h₁ hχ) Xo Yo Ca A₀ C₀)
include H

/-- The volume, centre-ray and slice norms of the caps for `b^vf_r`, `v = -4,…,3`, and the radial
data with the powers `-2,…,1`. -/
theorem weighted_le {A₁ B : ℝ} (hA : K ≤ A₁) (hC₀ : 0 ≤ √K * Ca)
    (hB : 4 * max 1 (√K * Ca) ≤ B) {v : ℤ} (hv : v ∈ Icc (-4:ℤ) 3) (e : SliceFrame Z.datum.slab)
    {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) :
    let u := (s.chordCap h₀ hc).signed e a k ((I.symbol s.r).weighted v)
    let b := ENNReal.ofReal (rank A₁ B s.annular.c k * Z.e s.r * (s.chordCap h₀ hc).γ)
    eLpNorm u 2 Z.charted.dV ≤ b ∧ Z.charted.ray (s.chordCap h₀ hc).ν u ≤ b ∧
      ∀ t ∈ Icc 0 S, eLpNorm (fun x => u (t,x)) 2 (PhaseSlab.sliceVolume Z.datum.slab t) ≤ b := by
  have h₂ := H.weight v hv s.r
  have h₃ : ENNReal.ofReal (4 * (√K * Ca) * (K * (s.transportCap hK hc).c) ^ k * (1 + k) ^ 2 *
      ((Z.localizerAt h₁ hχ).ε * (1/64) ^ s.r) * (s.transportCap hK hc).γ) ≤
      ENNReal.ofReal (rank A₁ B s.annular.c k * Z.e s.r * (s.chordCap h₀ hc).γ) :=
    ENNReal.ofReal_le_ofReal (rank_ge (s.transportCap hK hc) hA hB hC₀ (Z.e_pos s.r).le k)
  exact ⟨(h₂.bulk e a ha k).trans h₃,(h₂.centre e a ha k).trans h₃,
    fun t ht => (h₂.slices e a ha k t ht).trans h₃⟩

omit H in
/-- The weight of the rank is additive in the prefactor. -/
theorem rank_twice (A₁ B c₁ : ℝ) (k : ℕ) : rank A₁ B c₁ k = 2 * rank A₁ (B/2) c₁ k := by
  rw [rank,rank]
  ring

omit H in
theorem rank_pos {A₁ B : ℝ} (hA : 1 ≤ A₁) (hB : 0 ≤ B) (k : ℕ) : 0 ≤ rank A₁ B s.annular.c k := by
  have h₂ : 0 ≤ s.annular.c := s.annular.c_pos.le
  rw [rank]
  positivity

variable {a : ℝ} (hZ : Z.Supplied a)
include hZ

/-- The lapse row, the cap data of `st:fm137-1:physical-cap-input`. The norms on the sections of
`f_r` and `d_Pf_r` and the pointwise bound come from the estimates of the prefix. -/
theorem lapse_estimates (κ : SingleConstants) (hκ : κ.K = K) (hC₀ : 0 ≤ √K * Ca)
    (hB : 8 * max 1 (√K * Ca) ≤ κ.C) (ha : 2 * a ≤ κ.C) (hc' : s.Chord κ.K) :
    (s.chordCap κ.one_le_K hc').Estimates (κ := κ) (I.symbol s.r) := by
  subst hκ
  have he := (Z.e_pos s.r).le
  have ha₀ : 0 ≤ a := zero_le_one.trans hZ.one_le
  refine ⟨fun t ht v θ _ => ?_,fun q hq θ _ => ?_,fun e b hb k => ?_⟩
  · have h₂ : eLpNorm (fun x => Z.charted.gradP θ (fun q => Z.f s.r q θ) (t,x)) 2
        (Z.area t v θ) ≤ ENNReal.ofReal (a * Z.e s.r) := by
      refine le_trans (eLpNorm_mono fun x => ?_) (hZ.gradient s.r θ v t ht)
      exact (Z.charted.slope_le (q := (t,x)) ht θ (Z.symbol_smooth s.r θ)).1
    refine (add_le_add (hZ.section_le s.r θ v ht) h₂).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc a * Z.e s.r + a * Z.e s.r = 2 * a * Z.e s.r := by ring
      _ ≤ κ.C * Z.e s.r := mul_le_mul_of_nonneg_right ha he
  · refine (hZ.value s.r hq θ).trans (mul_le_mul_of_nonneg_right ?_ he)
    linarith
  · have h₂ := weighted_le (I := I) (h₀ := κ.one_le_K) H κ.K_le_A hC₀ (B := κ.C / 2)
      (by linarith) (v := 0) ⟨by norm_num,by norm_num⟩ e hb k
    rw [(I.symbol s.r).weighted_zero] at h₂
    refine (add_le_add h₂.1 h₂.2.1).trans ?_
    have h₃ : 0 ≤ rank κ.A (κ.C / 2) s.annular.c k * Z.e s.r * (s.chordCap κ.one_le_K hc').γ :=
      mul_nonneg (mul_nonneg (rank_pos (κ.one_le_K.trans κ.K_le_A)
        (by linarith [κ.one_le_C]) k) he) (s.chordCap κ.one_le_K hc').datum.γ_nonneg
    rw [← ENNReal.ofReal_add h₃ h₃]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change _ = rank κ.A κ.C s.annular.c k * Z.e s.r * (s.chordCap κ.one_le_K hc').γ
    rw [rank_twice κ.A κ.C]
    ring

/-- The bounds of `st:fm144-1:scalar-cap-input` with the base `A₁` and the constant `B`. -/
theorem scalar_bounds {A₁ B : ℝ} (hA : K ≤ A₁) (hC₀ : 0 ≤ √K * Ca)
    (hB : 4 * max 1 (√K * Ca) ≤ B) (ha : 2 * a ≤ B) :
    (s.chordCap h₀ hc).ScalarBounds (I.symbol s.r) A₁ B := by
  have he := (Z.e_pos s.r).le
  have ha₀ : 0 ≤ a := zero_le_one.trans hZ.one_le
  have hi {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) : -i ∈ Icc (-2:ℤ) 1 :=
    ⟨by linarith [hi.2],by linarith [hi.1]⟩
  have hv {v : ℤ} (hv : v ∈ Icc (-3:ℤ) 3) : v ∈ Icc (-4:ℤ) 3 := ⟨by linarith [hv.1],hv.2⟩
  refine ⟨fun e i h₂ k v h₃ => (weighted_le H hA hC₀ hB (hv h₃) e (hi h₂) k).1,
    fun e i h₂ k v h₃ => (weighted_le H hA hC₀ hB (hv h₃) e (hi h₂) k).2.1,fun θ _ v => ?_⟩
  have h₂ : eLpNorm (fun q => Z.f s.r q θ) ⊤ (Z.faceMeasure v θ) ≤
      ENNReal.ofReal (a * Z.e s.r) := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound ((Z.charted.face_ae v θ).mono fun q hq => ?_)
    exact hZ.value s.r hq θ
  have h₃ : (⨆ t ∈ Icc 0 S, eLpNorm (fun x => Z.f s.r (t,x) θ) 2 (Z.area t v θ)) ≤
      ENNReal.ofReal (a * Z.e s.r) := iSup₂_le fun t ht => hZ.section_le s.r θ v ht
  refine (add_le_add h₃ h₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc a * Z.e s.r + a * Z.e s.r = 2 * a * Z.e s.r := by ring
    _ ≤ B * Z.e s.r := mul_le_mul_of_nonneg_right ha he

end Curvature.Aggregation.CapChoice
