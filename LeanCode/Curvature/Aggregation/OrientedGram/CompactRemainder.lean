import Curvature.Aggregation.GeometricRows.Symbols
import Curvature.Aggregation.OrientedGram.CoefficientSplit
import Curvature.Aggregation.OrientedGram.PairRows
import Curvature.Aggregation.PreparedPair.Rows

/-!
# The compact remainder and its coefficient

Lemma `st:fd144-2:compact`. The first ordered identity for the scalars `f, f'` of a prepared pair is
rewritten with the splitting `c₊H = c₊(d+d') + iaC_B/λ'` of the transport coefficient. The rows
`c₊(Lf)f'`, `c₊f L'f'` and `c₊H ff'` add up to the multipliers of `A_tr` and of `C₂`, the row with
`N'f'` is `D₁` since `c₊q = ia/λ'`, and the row with `U(f')` is the seed. All these multipliers are
jointly continuous on the closed slab times the closed cap product and vanish off the compact
cylinder over the support of `χ₀`, so their densities are absolutely integrable. This gives
`⟨V_ν,V_ν'⟩ - I[c₊f U(f')] = A_tr + (D₁+C₂-B_S+B₀)(f,f')` in either order.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram
open PreparedPair
open Slab (side)

namespace OrientedGram

/-! ### The rows for real scalars -/

section Pointwise

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- The difference of two pair symbols is a pair symbol. -/
theorem PairSymbol.sub {K₀ : Set Space} {Q : Set (Space × Space)}
    {B B' : Event → Space × Space → ℂ} (h : PairSymbol J K₀ Q B) (h' : PairSymbol J K₀ Q B') :
    PairSymbol J K₀ Q fun q z => B q z - B' q z :=
  ⟨h.continuous.sub h'.continuous,fun q hq hq' z hz => by
    rw [h.off q hq hq' z hz,h'.off q hq hq' z hz,sub_zero]⟩

variable (P : SpherePhase D) {f g : Event → Sphere → ℝ}

/-- The trace `c₊fg'` for real scalars. -/
theorem traceSymbol_eq : traceSymbol P f g =
    firstTrace P (fun q θ => (f q θ : ℂ)) fun q θ => (g q θ : ℂ) := by
  funext q z
  rw [traceSymbol,firstTrace,Canonical.flux₁,Complex.ofReal_mul]

/-- For real scalars the five rows of the first identity are the seed, the row with `N'g'` and the
two rows `c₊(Yg'+fY')` and `iaC_Bfg'/λ'`. -/
theorem real_rows (hf : ∀ θ, ContDiffOn ℝ ∞ (fun q => f q θ) (side J.carrier Space))
    (hg : ∀ θ, ContDiffOn ℝ ∞ (fun q => g q θ) (side J.carrier Space)) {q : Event}
    (hq : q ∈ side J.carrier Space) {z : Space × Space} (hz : z.2 ≠ 0)
    (h₀ : Canonical.q P q (unit z.1) (unit z.2) ≠ 0) :
    let R := firstRow P (fun q θ => (f q θ : ℂ)) (fun q θ => (g q θ : ℂ)) q z
    seedSymbol P f g q z = R 2 ∧ normalSymbol P f g q z = R 3 ∧
      transportSymbol P f g q z = R 0 + R 1 + R 4 - coefficientSymbol P f g q z := by
  intro R
  have hl : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have dF (v : ℝ × Space) := deriv_real hq (point_differentiable hq (hf (unit z.1))) v
  have dG (v : ℝ × Space) := deriv_real hq (point_differentiable hq (hg (unit z.2))) v
  have h₁ : (Canonical.q P q (unit z.1) (unit z.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
  have h₂ : ((‖z.2‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  refine ⟨?_,?_,?_⟩
  · change _ = Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ * ((f q (unit z.1) : ℂ) *
      diff J (fun p => (g p (unit z.2) : ℂ)) q ((0:ℝ),Canonical.U P q (unit z.1) (unit z.2)))
    rw [dG,seedSymbol,Complex.ofReal_mul]
  · change _ = Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
      ((Canonical.q P q (unit z.1) (unit z.2) : ℂ) * (f q (unit z.1) : ℂ) *
        diff J (fun p => (g p (unit z.2) : ℂ)) q ((0:ℝ),PhaseSlab.normal P q (unit z.2)))
    rw [dG,normalSymbol,Canonical.cPlus]
    push_cast
    field_simp
  · have h := amplitude_split P hq.1 (unit z.1) (unit z.2) h₀ hl
    have r₀ : R 0 = Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
        (diff J (fun p => (f p (unit z.1) : ℂ)) q (P.L q (unit z.1)) * (g q (unit z.2) : ℂ)) := rfl
    have r₁ : R 1 = Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
        ((f q (unit z.1) : ℂ) * diff J (fun p => (g p (unit z.2) : ℂ)) q (P.L q (unit z.2))) := rfl
    have r₄ : R 4 = Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
        ((firstCoefficient P q (unit z.1) (unit z.2) : ℂ) *
          ((f q (unit z.1) : ℂ) * (g q (unit z.2) : ℂ))) := rfl
    rw [r₀,r₁,r₄,dF,dG,transportSymbol,slopeSum,nullSlope,nullSlope,PreparedPair.coefficientSymbol,
      Canonical.amplitude]
    push_cast at h ⊢
    linear_combination (-(f q (unit z.1) : ℂ) * (g q (unit z.2) : ℂ)) * h

end Pointwise

end OrientedGram

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### Convergence of the rows -/

/-- The seed, the transport row, the trace, the normal row and the coefficient row converge. -/
theorem remainder_rows : d.ConvergentRow (seedSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (transportSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (traceSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (normalSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (PreparedPair.coefficientSymbol d.phase d.f d.f) := by
  have w := d.cap_weights
  obtain ⟨hf,hs,hK,h₀⟩ := d.row_scalars
  let Q := capPairs d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1)
  have hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0 := fun z hz => w.nonzero hz
  have hq : ∀ q ∈ side (Icc 0 d.S) Space, ∀ z ∈ Q,
      Canonical.q d.phase q (unit z.1) (unit z.2) ≠ 0 :=
    fun q hq z hz => (d.row_domain hq.1 (d.caps_eq ▸ hz)).2
  have h₁ : ∀ q ∈ side (Icc 0 d.S) Space, q.2 ∉ tsupport C.χ₀ → ∀ θ, d.f q θ = 0 :=
    fun q hq hq' θ => (h₀ q hq.1 hq' θ).1
  have h₂ : ∀ q ∈ side (Icc 0 d.S) Space, q.2 ∉ tsupport C.χ₀ → ∀ θ, d.F q θ = 0 :=
    fun q hq hq' θ => by rw [F,h₁ q hq hq' θ,Complex.ofReal_zero]
  have hF := joint_complex hf
  obtain ⟨-,t,-,r,-⟩ := row_symbols (Q := Q) hF hF hK.isClosed h₂ hQ hq
  have hc : PairSymbol d.X.time (tsupport C.χ₀) Q
      (PreparedPair.coefficientSymbol d.phase d.f d.f) :=
    GeometricRows.inputSymbol_pair hQ (fun q hq z hz =>
      (d.row_domain hq.1 (d.caps_eq ▸ hz)).1) hf hf h₁
  have e {q : Event} (hq' : q ∈ side (Icc 0 d.S) Space) {z : Space × Space} (hz : z ∈ Q) :=
    real_rows d.phase hs hs hq' (hQ z hz).2 (hq q hq' z hz)
  have a {B : Event → Space × Space → ℂ} (hB : PairSymbol d.X.time (tsupport C.χ₀) Q B) :
      d.ConvergentRow B := (hB.absolute w hK).convergent
  refine ⟨a (GeometricRows.pair_congr (r 2) fun q hq z hz => (e hq hz).1),
    a (GeometricRows.pair_congr ((((r 0).add (r 1)).add (r 4)).sub hc)
      fun q hq z hz => (e hq hz).2.2),?_,
    a (GeometricRows.pair_congr (r 3) fun q hq z hz => (e hq hz).2.1),a hc⟩
  rw [traceSymbol_eq]
  exact a t

/-- The ordered integral is additive on absolutely integrable rows. -/
theorem admissible_add {B B' : Event → Space × Space → ℂ} (h : d.Admissible d.X.dV B)
    (h' : d.Admissible d.X.dV B') : d.Admissible d.X.dV (fun q z => B q z + B' q z) ∧
      (d.I fun q z => B q z + B' q z) = d.I B + d.I B' := by
  have hd (w : Event × (Space × Space)) : d.density (fun q z => B q z + B' q z) w.1 w.2 =
      d.density B w.1 w.2 + d.density B' w.1 w.2 := by
    rw [d.density_eq,d.density_eq,d.density_eq]
    ring
  have h₀ : Integrable (fun w : Event × (Space × Space) => d.density B w.1 w.2 +
      d.density B' w.1 w.2) (d.X.dV.prod d.frequencies) := Integrable.add h h'
  have h₁ : d.Admissible d.X.dV fun q z => B q z + B' q z := by
    change Integrable (fun w : Event × (Space × Space) =>
      d.density (fun q z => B q z + B' q z) w.1 w.2) _
    exact h₀.congr (.of_forall fun w => (hd w).symm)
  rw [d.I_eq h₁,d.I_eq h,d.I_eq h',← integral_add h h']
  exact ⟨h₁,integral_congr_ae (.of_forall hd)⟩

/-! ### The lemma -/

/-- The conclusions of Lemma `st:fd144-2:compact` for the given order. -/
structure CompactRemainder : Prop where
  /-- The input `aa'ff'`, the seed `c₊f U(f')` and the rows of `A_tr`, `B_t`, `D₁` and `C₂` are
  absolutely integrable for the product measures of the bulk and of the slices. -/
  convergent : d.ConvergentRow (inputRow d.phase d.F d.F) ∧
    d.ConvergentRow (seedSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (transportSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (traceSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (normalSymbol d.phase d.f d.f) ∧
    d.ConvergentRow (PreparedPair.coefficientSymbol d.phase d.f d.f)
  /-- The cap fields are complex functions in `L²(dV)`. -/
  fields : ∀ m, MemLp (d.capField m) 2 d.X.dV
  /-- `⟨V_ν,V_ν'⟩ - I[c₊f U(f')] = A_tr + (D₁+C₂-B_S+B₀)(f,f')`. -/
  identity : (∫ q, d.capField 0 q * conj (d.capField 1 q) ∂d.X.dV) -
      d.I (seedSymbol d.phase d.f d.f) =
    d.Atr + (d.D₁ d.f d.f + d.C₂ d.f d.f - d.Bt d.f d.f d.S + d.Bt d.f d.f 0)
  /-- The pairing `⟨v,w⟩ = ∫ v conj w dV` is linear in its first slot. -/
  linear : ∀ (z : ℂ) (v v' w : Event → ℂ), MemLp v 2 d.X.dV → MemLp v' 2 d.X.dV →
    MemLp w 2 d.X.dV → ∫ q, (z * v q + v' q) * conj (w q) ∂d.X.dV =
      z * ∫ q, v q * conj (w q) ∂d.X.dV + ∫ q, v' q * conj (w q) ∂d.X.dV
  /-- On the cap product `h > 0`, and `C_B` is the coefficient `F` of the canonical amplitude. -/
  canonical : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ z ∈ d.caps,
    q ∈ Canonical.domain d.phase (unit z.1) (unit z.2) ∧
    Canonical.F d.phase q (unit z.1) (unit z.2) =
      d.X.tau q (unit z.1) / Canonical.q d.phase q (unit z.1) (unit z.2) -
        Canonical.chi d.phase q (unit z.2) (Canonical.U d.phase q (unit z.1) (unit z.2))
          (Canonical.U d.phase q (unit z.1) (unit z.2)) /
            Canonical.q d.phase q (unit z.1) (unit z.2) ^ 2 +
        2 * Canonical.Xi d.phase q (unit z.2) (Canonical.U d.phase q (unit z.1) (unit z.2)) /
          Canonical.q d.phase q (unit z.1) (unit z.2) +
        d.X.datum.slab.k q (d.X.N q (unit z.2)) (d.X.N q (unit z.2))
  /-- `c₊H = c₊(d+d') + iaC_B/λ'` for the scalar amplitudes, with `H = τ - Lq/q`. -/
  splitting : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ z ∈ d.caps,
    Canonical.cPlus d.phase q (unit z.1) (unit z.2) ‖z.2‖ *
        (firstCoefficient d.phase q (unit z.1) (unit z.2) : ℂ) =
      Canonical.cPlus d.phase q (unit z.1) (unit z.2) ‖z.2‖ *
        ((Canonical.nonaffinity d.phase q (unit z.1) +
          Canonical.nonaffinity d.phase q (unit z.2) : ℝ) : ℂ) +
      Complex.I * (Canonical.a d.phase q (unit z.1) : ℂ) *
        (Canonical.F d.phase q (unit z.1) (unit z.2) : ℂ) / ((‖z.2‖ : ℝ) : ℂ)

/-- **Lemma** `st:fd144-2:compact`, in the given and in the opposite order. -/
theorem compact_remainder : d.CompactRemainder ∧ d.swap.CompactRemainder := by
  suffices H : ∀ d : PairDatum C κ, d.CompactRemainder from ⟨H d,H d.swap⟩
  intro d
  have b := d.pair_bounds.1
  obtain ⟨c₂,ct,cb,c₃,c₄⟩ := d.remainder_rows
  obtain ⟨-,hs,-,-⟩ := d.row_scalars
  have hz {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (hz : z ∈ d.caps) :
      z.2 ≠ 0 ∧ Canonical.q d.phase q (unit z.1) (unit z.2) ≠ 0 :=
    ⟨norm_pos_iff.mp (d.across hq hz).2.1.2,(d.row_domain hq hz).2⟩
  have e {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (h : z ∈ d.caps) :=
    real_rows d.phase hs hs (q := q) ⟨hq,mem_univ _⟩ (hz hq h).1 (hz hq h).2
  refine ⟨⟨b.rows.1,c₂,ct,cb,c₃,c₄⟩,fun m => (b.fields m).2,?_,fun z v v' w hv hv' hw => ?_,
    fun q hq z h => ⟨(d.row_domain hq h).1,(d.row_coefficients hq _ _).2.2.2.1⟩,
    fun q hq z h => amplitude_split d.phase hq _ _ (hz hq h).2
      (norm_ne_zero_iff.mpr (hz hq h).1)⟩
  · have i₂ : d.I (seedSymbol d.phase d.f d.f) = d.I fun q z => firstRow d.phase d.F d.F q z 2 :=
      d.I_congr fun q hq z h => (e hq h).1
    have i₃ : d.D₁ d.f d.f = d.I fun q z => firstRow d.phase d.F d.F q z 3 :=
      d.I_congr fun q hq z h => (e hq h).2.1
    have i₄ : d.Atr + d.C₂ d.f d.f = (d.I fun q z => firstRow d.phase d.F d.F q z 0) +
        (d.I fun q z => firstRow d.phase d.F d.F q z 1) +
          d.I fun q z => firstRow d.phase d.F d.F q z 4 := by
      have r := b.rows.2.2.2.1
      have r₀ := d.admissible_add (r 0).bulk (r 1).bulk
      rw [Atr,C₂,← (d.admissible_add ct.bulk c₄.bulk).2,← r₀.2,
        ← (d.admissible_add r₀.1 (r 4).bulk).2]
      refine d.I_congr fun q hq z h => ?_
      rw [(e hq h).2.2]
      exact sub_add_cancel _ _
    have iS (t : ℝ) : d.Bt d.f d.f t = d.It t (firstTrace d.phase d.F d.F) := by
      rw [Bt,traceSymbol_eq]
      rfl
    have h := b.first
    rw [b.input.2.2,Fin.sum_univ_five,← iS,← iS,← i₂,← i₃] at h
    linear_combination h - i₄
  · have h₁ : Integrable (fun q => v q * conj (w q)) d.X.dV := hv.integrable_mul (q := 2) hw.star
    have h₂ : Integrable (fun q => v' q * conj (w q)) d.X.dV := hv'.integrable_mul (q := 2) hw.star
    rw [← integral_const_mul,← integral_add (h₁.const_mul z) h₂]
    exact integral_congr_ae (.of_forall fun q => by ring)

end PairDatum

end Curvature.Aggregation
