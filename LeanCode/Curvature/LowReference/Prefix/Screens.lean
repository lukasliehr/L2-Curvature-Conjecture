import Curvature.LowReference.Prefix.ScreensConnection
import Curvature.LowReference.Prefix.ScreensTime

/-!
# Screen norms on the signed faces

Lemma `st:fd180-2:screens`. The low choices and a bound `C_Y ≥ 1` are fixed. On a prefix with the
bounds of the remainder lemma, suppose that the norm Y of every independent entry of the potential
on the full interval is at most `C_Y(ε + Mm²)`, where `m = Mε`. Then both signs give fixed-phase
data with comparison two, and with a constant depending only on the low choices, `C_Y` and the
constant of the remainder lemma
`‖d²B‖_{L^∞_tL²} + sup_H ‖∇_P dB‖_{L²(H)} ≤ C(ε + Mm²)` and
`sup_H (‖∇_P(TB)‖_{L²(H)} + ‖∇_P A‖_{L²(H)}) ≤ C(ε + Mm² + m²)`.
The suprema run over both signs, all directions and levels, and all time cuts. The restriction
`m ≤ 1` is not needed.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse.Fields (mixed_top_of_leaf)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Recovery (traceNumber traceNumber_pos)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Definitions

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- `sup_H ‖∇_P F‖_{L²(H)}` over the faces `H = H_{r,s}(σ,ω,v)`. -/
def Record.screenNorm {ι : Type*} [Fintype ι] (F : ι → ChartPoint → ℝ) : ℝ≥0∞ :=
  ⨆ (σ : Sign) (θ : Sphere) (v : ℝ) (r : ℝ) (s : ℝ),
    eLpNorm (N.phases.screen σ θ F) 2 (N.cutMeasure r s σ θ v)

/-- A cut has at most the norm of the full face. -/
theorem Record.cut_le {f : N.datum.framed.times × Space → ℝ} (r s : ℝ) (σ : Sign) (θ : Sphere)
    (v : ℝ) : eLpNorm f 2 (N.cutMeasure r s σ θ v) ≤ eLpNorm f 2 (N.phases.face σ θ v) :=
  eLpNorm_mono_measure _ Measure.restrict_le_self

end Definitions

/-- The conclusions of `st:fd180-2:screens` with the constant `C`, where `m = Mε`. -/
structure Prefix.ScreenBounds {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (C : ℝ) : Prop where
  /-- Both signs give fixed-phase data with comparison two. -/
  fixed : ∀ σ : Sign, N.record.phases.Fixed σ 2
  /-- `‖d²B‖_{L^∞_tL²} + sup_H ‖∇_P dB‖_{L²(H)} ≤ C(ε + Mm²)`. -/
  hessian : N.record.datum.framed.mixed ⊤ 2
        (N.record.datum.framed.d (N.record.datum.framed.d N.record.potentials)) +
      N.record.screenNorm (N.record.datum.framed.d N.record.potentials) ≤
    ENNReal.ofReal (C*(ε + M*(M*ε)^2))
  /-- The slice bound of `d²B` at each `t ∈ [0,S]`. -/
  leaf : ∀ t ∈ Icc 0 N.record.S, N.record.datum.framed.leafSize t 2
      (N.record.datum.framed.d (N.record.datum.framed.d N.record.potentials)) ≤
    ENNReal.ofReal (C*(ε + M*(M*ε)^2))
  /-- `sup_H (‖∇_P(TB)‖_{L²(H)} + ‖∇_P A‖_{L²(H)}) ≤ C(ε + Mm² + m²)`. -/
  sections : (⨆ (σ : Sign) (θ : Sphere) (v : ℝ) (r : ℝ) (s : ℝ),
      (eLpNorm (N.record.phases.screen σ θ (N.record.datum.framed.dt N.record.potentials)) 2
          (N.record.cutMeasure r s σ θ v) +
        eLpNorm (N.record.phases.screen σ θ N.record.datum.framed.pairs) 2
          (N.record.cutMeasure r s σ θ v))) ≤
    ENNReal.ofReal (C*(ε + M*(M*ε)^2 + (M*ε)^2))

private theorem first_arithmetic {Y C e : ℝ} (hC : 72*Y ≤ C) (he : 0 ≤ e) :
    18 * ENNReal.ofReal (Y*e) + 3 * (18 * ENNReal.ofReal (Y*e)) ≤ ENNReal.ofReal (C*e) := by
  have h : ENNReal.ofReal (72*(Y*e)) = 72 * ENNReal.ofReal (Y*e) := by
    rw [ENNReal.ofReal_mul (p := 72) (by norm_num),ENNReal.ofReal_ofNat]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal
    ((mul_assoc 72 Y e).symm.trans_le (mul_le_mul_of_nonneg_right hC he)))
  rw [h]
  ring

private theorem extended_arithmetic {a b c t z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hz : 0 ≤ z) :
    18 * (ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal c) +
      18 * (ENNReal.ofReal t * (ENNReal.ofReal z + ENNReal.ofReal z) + 9 * ENNReal.ofReal a) =
      ENNReal.ofReal (18*(a + b*c) + 18*(t*(z + z) + 9*a)) := by
  have h₁ (x : ℝ) : 18 * ENNReal.ofReal x = ENNReal.ofReal (18*x) := by
    rw [ENNReal.ofReal_mul (p := 18) (by norm_num),ENNReal.ofReal_ofNat]
  have h₂ (x : ℝ) : 9 * ENNReal.ofReal x = ENNReal.ofReal (9*x) := by
    rw [ENNReal.ofReal_mul (p := 9) (by norm_num),ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_add ha (by positivity),h₁,
    ← ENNReal.ofReal_add hz hz,← ENNReal.ofReal_mul ht,h₂,
    ← ENNReal.ofReal_add (by positivity) (by positivity),h₁,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem second_arithmetic {Y K T C₂ e m : ℝ} (hY : 0 ≤ Y) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (h₂ : 0 ≤ C₂) (he : 0 ≤ e) (hm : 0 ≤ m) :
    18 * (ENNReal.ofReal (Y*e) + ENNReal.ofReal (30*K^2*(K*m)) * ENNReal.ofReal (C₂*m)) +
      18 * (ENNReal.ofReal T * (ENNReal.ofReal (C₂*m^2) + ENNReal.ofReal (C₂*m^2)) +
        9 * ENNReal.ofReal (Y*e)) ≤
      ENNReal.ofReal ((180*Y + (540*K^3 + 36*T)*C₂)*(e + m^2)) := by
  rw [extended_arithmetic (by positivity) (by positivity) (by positivity) hT (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : 0 ≤ (540*K^3 + 36*T)*C₂*e := by positivity
  have h₃ : 0 ≤ 180*Y*m^2 := by positivity
  linarith

/-- **Lemma** `st:fd180-2:screens`. The constant depends only on the low choices, on `C_Y` and on
the constant `C₂` of the bounds of the remainder lemma, which itself is chosen after the low
choices by `remainder_bounds`. -/
theorem screen_bounds (Q : PrefixChoices p) {CY C₂ : ℝ} (hY : 1 ≤ CY) (h₂ : 1 ≤ C₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M d ε : ℝ} (N : Prefix.{u} Q M d ε), N.RemainderBounds C₂ →
      (∀ a, N.record.datum.geometry.labelled.Y N.record.datum.geometry.labelled.full
        (N.record.potentials a ∘ incl) ≤ ENNReal.ofReal (CY*(ε + M*(M*ε)^2))) →
      N.ScreenBounds C := by
  have hY₀ : 0 ≤ CY := zero_le_one.trans hY
  have hC₀ : 0 ≤ C₂ := zero_le_one.trans h₂
  have hT : 0 < traceNumber 2 := traceNumber_pos one_le_two
  have hK₂ : 0 ≤ (540*|Q.wave.K|^3 + 36*traceNumber 2)*C₂ := by positivity
  refine ⟨180*CY + (540*|Q.wave.K|^3 + 36*traceNumber 2)*C₂,by linarith,fun {M d ε} N H hy => ?_⟩
  set C := 180*CY + (540*|Q.wave.K|^3 + 36*traceNumber 2)*C₂ with hC
  have hw := N.optical.wave
  have hK : 0 ≤ Q.wave.K := zero_le_one.trans hw.one_le_K
  have hε : 0 ≤ ε := hw.eps_nonneg
  have hM : 0 ≤ M := zero_le_one.trans N.one_le
  have hm : 0 ≤ M*ε := mul_nonneg hM hε
  have he : 0 ≤ ε + M*(M*ε)^2 := by positivity
  have hleaf : ∀ t ∈ Icc 0 N.record.S, N.record.datum.framed.leafSize t 2
      (N.record.datum.framed.d (N.record.datum.framed.d N.record.potentials)) ≤
        18 * ENNReal.ofReal (CY*(ε + M*(M*ε)^2)) := fun t ht => N.record.potential_second hy ht
  have hr (t : ℝ) (ht : t ∈ Icc 0 N.record.S) := H.remainder_leaf t ht
  have hfirst := first_arithmetic (Y := CY) (C := C) (by linarith) he
  refine ⟨N.optical.fixed,?_,fun t ht => (hleaf t ht).trans (le_self_add.trans hfirst),?_⟩
  · refine (add_le_add (mixed_top_of_leaf hleaf) ?_).trans hfirst
    refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup_le fun r => iSup_le fun s =>
      (N.record.cut_le r s σ θ v).trans ?_
    refine (N.record.datum.geometry.screen_hessian N.record.potential_labels hy).trans_eq ?_
    have hc : Fintype.card (Fin 3 × Strategy.Pair) = 18 := by decide
    rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    rfl
  · refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup_le fun r => iSup_le fun s =>
      (add_le_add ((N.record.cut_le r s σ θ v).trans
        (N.optical.screen_potential_time hy H.leaf σ θ v))
          ((N.record.cut_le r s σ θ v).trans (N.optical.screen_pairs hy
            (fun t ht => ((le_self_add.trans le_add_self).trans le_self_add).trans (hr t ht))
              (fun t ht => le_add_self.trans (hr t ht)) σ θ v))).trans ?_
    have h := second_arithmetic (T := traceNumber 2) hY₀ hK hT.le hC₀ he hm
    rwa [hC,abs_of_nonneg hK]

end Curvature.NormalRecord
