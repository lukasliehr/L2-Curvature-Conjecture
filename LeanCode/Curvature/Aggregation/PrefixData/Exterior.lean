import Curvature.Aggregation.PrefixData.Initial
import Curvature.Strategy.Selected.AnnulusBounds

/-!
# Exterior records at both sizes

Lemma `st:fd147-3:exterior-data`. The upper bounds of a normal prefix are nonnegative multiples of
its size or of the square of the size. So the record at `m` is also a record at `η ≥ m` with the
same fields and the same sequence, and the comparison constant can be enlarged. The coefficient and
phase witnesses of field (3) apply at both sizes to `u_-`.
-/

open Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Sphere)
open Einstein (SpatialVector)
open Exterior (buffer enlargedEnvelope radius)
open Harmonic (X)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.NormalData (minus)
open Strategy.Selected (rising rising_input)

/-- A normal prefix at the size `m` is one at every size `η ∈ [m,1]`, with the same fields and any
larger comparison constant. -/
theorem prefix_enlarge {p : Exterior.Parameters} {m η Λ : ℝ} {f : Exterior.Fields}
    (h : Exterior.Prefix p m f) (hΛ : p.Λ ≤ Λ) (hm : m ≤ η) (hη : η ≤ 1) :
    Exterior.Prefix { p with Λ := Λ, ellipticity := p.ellipticity.trans hΛ } η f := by
  have hK : 0 ≤ p.K := zero_le_one.trans p.size
  have hm₀ : 0 ≤ m := h.input.small.1
  have hp : p.K * m ≤ p.K * η := mul_le_mul_of_nonneg_left hm hK
  have h₁ : ENNReal.ofReal (p.K * m) ≤ ENNReal.ofReal (p.K * η) := ENNReal.ofReal_le_ofReal hp
  exact {
    input := {
      small := ⟨hm₀.trans hm,hη⟩
      time := h.input.time
      geometry := h.input.geometry
      maximal := h.input.maximal
      bounds := fun z hz v =>
        ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le p.ellipticity) hΛ)
          (sq_nonneg _)).trans (h.input.bounds z hz v).1,
          (h.input.bounds z hz v).2.trans (mul_le_mul_of_nonneg_right hΛ (sq_nonneg _))⟩
      lapse := h.input.lapse
      six := h.input.six
      grad := h.input.grad
      energy := fun t ht => (h.input.energy t ht).trans h₁
      deviation := fun t ht => (h.input.deviation t ht).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀ hm 2) hK))
      log := fun t ht => (h.input.log t ht).trans h₁
      nonneg := h.input.nonneg
      square := fun N => (h.input.square N).trans (pow_le_pow_left₀ (mul_nonneg hK hm₀) hp 2)
      slow := h.input.slow
      initial := h.input.initial }
    inner := h.inner
    six := h.six
    grad := h.grad
    energy := fun t ht => (h.energy t ht).trans h₁ }

namespace Base

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (Y : Base.{u} C μ ε)

/-- The phase `u_-` with its affine cap for `|x| > 3/2` is an exterior phase. -/
theorem phase_input (e : ℕ → ℝ) :
    Exterior.PhaseInput (Y.T.slab.cartesian e) (3/2) (Y.T.u minus) := by
  have h : rising Y.T minus = Y.T.u minus := funext fun q => increasing_minus Y.T q
  have H := rising_input (T := Y.T) minus one_le_two (fun t ht x => Y.uniform.lapse t ht x)
    (fun t ht x v => Y.uniform.comparison t ht x v) e (R₀ := 3/2) (by norm_num) fun x hx θ => by
      rw [h,(Y.caps x θ).1]
      exact (Y.caps x θ).2.2.2 (.inl hx.le)
  rwa [h] at H

/-- **Lemma** `st:fd147-3:exterior-data`. For `η ≤ min(1,η_ext)` one nonnegative sequence gives
normal prefixes at `m` and at `η` with the same fields, for the parameters of field (3). At both
sizes the coefficient bounds hold on the enlarged annuli from `R_b` on, and the phase estimates hold
for `u_-` from `R_ext` on in every order, with the envelopes `E_{2^j}(z) = e_j+z²2^{-j/2}`. Their
`ℓ²` norms are at most `(K_e+√2)z`. The product keeps the bulk and slice bounds of the reference
prefix at `m`. -/
theorem exterior_records (hη : Y.record.q.η ≤ min 1 C.ηext) :
    ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
      Optical.Lapse.ReferenceBounds C.low.exterior Y.record.datum.normalData ∧
      ∀ z, z = Y.record.q.m ∨ z = Y.record.q.η →
        ∃ hp : Exterior.Prefix C.ext.par z (Y.T.slab.cartesian e),
          (∀ j, radius C.ext.jb ≤ radius j → ∀ (k : ℕ) (U : Set SpatialVector),
            U ⊆ buffer (radius j) 3 →
              Exterior.Coefficients.Bounds (Y.T.slab.cartesian e) z j k U (C.ext.coef k) ∧
              (k ≤ 1 → Exterior.Coefficients.CurvatureBound (Y.T.slab.cartesian e) j k U
                (C.ext.coef k))) ∧
          (∀ j, radius C.ext.jE ≤ radius j →
            (∀ k : ℕ, 1 ≤ k →
              Exterior.Phase.Pointwise hp.input (Y.phase_input e) j k (C.ext.C k)) ∧
            Exterior.Phase.Additional hp.input (Y.phase_input e) j (C.ext.C 6)) ∧
          ∃ h : Memℓp (enlargedEnvelope z e) 2,
            ‖(⟨enlargedEnvelope z e,h⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ (C.ext.par.K + √2) * z := by
  obtain ⟨e,he,hp,-⟩ := Y.record.outputs.exterior
  refine ⟨e,he,Y.record.outputs,fun z hz => ?_⟩
  have hs := Y.record.sizes
  have hz₀ : Y.record.q.m ≤ z ∧ z ≤ Y.record.q.η := by
    rcases hz with rfl | rfl
    · exact ⟨le_rfl,hs.2.2.2.2.1⟩
    · exact ⟨hs.2.2.2.2.1,le_rfl⟩
  have h₁ : z ≤ 1 := (hz₀.2.trans hη).trans (min_le_left _ _)
  have h₂ : z ≤ C.ext.ηE := (hz₀.2.trans hη).trans (min_le_right _ _)
  have hq : Exterior.Prefix C.ext.par z (Y.T.slab.cartesian e) := by
    rw [C.par]
    exact prefix_enlarge hp C.ratio_le hz₀.1 h₁
  have h₀ : 0 ≤ z := hq.input.small.1
  refine ⟨hq,C.ext.coefficients.estimates hq (h₂.trans C.ext.small.2),
    fun j hj => C.ext.phase hq h₂ (Y.phase_input e) j hj,?_⟩
  obtain ⟨h,hn⟩ := C.ext.coefficients.envelope hq (h₂.trans C.ext.small.2)
  refine ⟨h,hn.trans ?_⟩
  have h₃ : z ^ 2 ≤ z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg 2)]

end Base

end Curvature.Aggregation.PrefixData
