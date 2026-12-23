import Curvature.Aggregation.AngularProducts.Pair
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.HessianProjection.NullCurrents

/-!
# The null currents and their traces on a signed prefix

Definition `st:angular:products`. The currents of an ordered pair at the frequencies `ξ = λω` and
`ξ' = λ'ω'` of the two closed annular caps are formed with the full cut symbols `F = f_ω` and
`G = f_ω'` and their spacetime derivatives, before any integration. Since `q < 0` on the closed
slab, the currents are smooth up to the two time faces, and their traces there are the values of the
smooth fields with one-sided derivatives. In the opposite order both currents are evaluated anew.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.Slab (side)

/-! ### Regularity on the closed slab -/

section Smooth

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ θ' : Sphere)

private theorem real_complex {f : Event → ℝ} (h : ContDiffOn ℝ ∞ f (side J.carrier Space)) :
    ContDiffOn ℝ ∞ (fun q => (f q : ℂ)) (side J.carrier Space) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn h

/-- The normal, the vector `U = N - sN'`, the scalar `q` and `a = b⁻¹` are smooth on the closed
slab. -/
theorem pair_fields_smooth :
    ContDiffOn ℝ ∞ (fun q => PhaseSlab.normal P q θ) (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun q => Canonical.U P q θ θ') (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun q => Canonical.q P q θ θ') (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun q => Canonical.a P q θ) (side J.carrier Space) := by
  have hN (θ : Sphere) := Buffer.vector_contDiff (Canonical.smooth_normal P (mem_univ θ))
  have hs : ContDiffOn ℝ ∞ (fun q => Canonical.s P q θ θ') (side J.carrier Space) := by
    refine (((Buffer.metric_contDiff D).clm_apply (hN θ)).clm_apply (hN θ')).congr fun q _ => ?_
    change _ = D.metric q (0,PhaseSlab.normal P q θ) (0,PhaseSlab.normal P q θ')
    rw [PhaseSlab.metric_slice]
    simp [Canonical.s]
  exact ⟨(hN θ).snd,(hN θ).snd.sub (hs.smul (hN θ').snd),hs.sub contDiffOn_const,
    (Buffer.lapse_contDiff P θ).inv fun q hq => (P.b_pos hq.1 (mem_univ θ)).ne'⟩

variable {θ θ'} {l l' : ℝ} {f g : Event → ℂ}

/-- The densities `c₊FG`, `C F U(G)` and the currents `J₁, J₂` are smooth on the closed slab if the
functions `F, G` are smooth there and `q` has no zero. -/
theorem currents_smooth (hf : ContDiffOn ℝ ∞ f (side J.carrier Space))
    (hg : ContDiffOn ℝ ∞ g (side J.carrier Space))
    (hq : ∀ q : Event, q.1 ∈ J.carrier → Canonical.q P q θ θ' ≠ 0) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    ContDiffOn ℝ ∞ (fun q => Canonical.flux₁ P q θ θ' l' f g) (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun q => Canonical.flux₂ P q θ θ' l l' f g) (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun q => Canonical.current₁ P q θ θ' l' f g) (side J.carrier Space) ∧
    ContDiffOn ℝ ∞ (fun q => Canonical.current₂ P q θ θ' l l' f g) (side J.carrier Space) := by
  obtain ⟨-,hU,hQ,ha⟩ := pair_fields_smooth P θ θ'
  have h₁ : ContDiffOn ℝ ∞ (fun q => Canonical.flux₁ P q θ θ' l' f g) (side J.carrier Space) := by
    have h₀ : ContDiffOn ℝ ∞ (fun q => Complex.I * ((Canonical.a P q θ : ℝ) : ℂ) *
        (((l' * Canonical.q P q θ θ' : ℝ) : ℂ))⁻¹) (side J.carrier Space) :=
      (contDiffOn_const.mul (real_complex ha)).mul ((real_complex (contDiffOn_const.mul hQ)).inv
        fun q hq' => Complex.ofReal_ne_zero.mpr (mul_ne_zero hl' (hq q hq'.1)))
    exact (h₀.congr fun q _ => div_eq_mul_inv _ _).mul (hf.mul hg)
  have h₂ : ContDiffOn ℝ ∞ (fun q => Canonical.flux₂ P q θ θ' l l' f g)
      (side J.carrier Space) := by
    have h₃ : ContDiffOn ℝ ∞ (fun q => Canonical.cPair P q θ θ' l l') (side J.carrier Space) :=
      contDiffOn_const.div (contDiffOn_const.mul (hQ.pow 2)) fun q hq' =>
        mul_ne_zero (mul_ne_zero hl hl') (pow_ne_zero 2 (hq q hq'.1))
    have h₄ : ContDiffOn ℝ ∞ (fun q => Canonical.pairD P q θ θ' g) (side J.carrier Space) :=
      (hg.fderivWithin (NormalSlab.side_unique J Space) (by simp)).clm_apply
        (contDiffOn_const.prodMk hU)
    exact (real_complex h₃).mul (hf.mul h₄)
  have h₅ {z : Event → ℂ} {Y : Event → ℝ × Space} (hz : ContDiffOn ℝ ∞ z (side J.carrier Space))
      (hY : ContDiffOn ℝ ∞ Y (side J.carrier Space)) :
      ContDiffOn ℝ ∞ (fun q => Canonical.complexVector (z q) (Y q)) (side J.carrier Space) :=
    ((Complex.reCLM.contDiff.comp_contDiffOn hz).smul hY).prodMk
      ((Complex.imCLM.contDiff.comp_contDiffOn hz).smul hY)
  exact ⟨h₁,h₂,h₅ h₁.neg (Buffer.vector_contDiff (P.smooth_L (mem_univ θ))),
    h₅ h₂.neg (Buffer.vector_contDiff (P.smooth_L (mem_univ θ')))⟩

end Smooth

/-! ### The currents of an ordered pair -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {κ : ProductConstants} {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}

/-- The full cut symbol `f_ω = χ₀τ(b-1)^p` as a complex scalar on the slab. -/
def SignedPrefix.cutSymbol (X : SignedPrefix C S η) (r : ℕ) (θ : Sphere) (q : Event) : ℂ :=
  (X.f r q θ : ℂ)

theorem SignedPrefix.cutSymbol_smooth (X : SignedPrefix C S η) (r : ℕ) (θ : Sphere) :
    ContDiffOn ℝ ∞ (X.cutSymbol r θ) (side (Icc 0 S) Space) := by
  obtain ⟨lo,hi,h₁,h₂⟩ := X.charted.symbol_interval
    { R := C.R, pos := C.R_pos, χ₀ := C.χ₀, smooth := C.smooth, mem := C.range, one := C.one,
      zero := C.zero }
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((SignedPrefix.LabelInterval.symbol (X := X) ⟨h₁,h₂⟩ r).f_smooth θ)

namespace PairChoice

variable (o : PairChoice X)

/-- The density `c₊FG` at the frequencies `(ξ,ξ') = (λω,λ'ω')`. -/
def flux₁ (z : Space × Space) (q : Event) : ℂ :=
  Canonical.flux₁ X.phase q (unit z.1) (unit z.2) ‖z.2‖ (X.cutSymbol o.r (unit z.1))
    (X.cutSymbol o.r (unit z.2))

/-- The density `C F U(G)` at the frequencies `(ξ,ξ') = (λω,λ'ω')`. -/
def flux₂ (z : Space × Space) (q : Event) : ℂ :=
  Canonical.flux₂ X.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ (X.cutSymbol o.r (unit z.1))
    (X.cutSymbol o.r (unit z.2))

/-- The current `J₁ = -c₊FG L` of the ordered pair, with `F = f_ω` and `G = f_ω'`. -/
def current₁ (z : Space × Space) (q : Event) : (ℝ × Space) × (ℝ × Space) :=
  Canonical.current₁ X.phase q (unit z.1) (unit z.2) ‖z.2‖ (X.cutSymbol o.r (unit z.1))
    (X.cutSymbol o.r (unit z.2))

/-- The current `J₂ = -C F U(G) L'` of the ordered pair, with `F = f_ω` and `G = f_ω'`. -/
def current₂ (z : Space × Space) (q : Event) : (ℝ × Space) × (ℝ × Space) :=
  Canonical.current₂ X.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ (X.cutSymbol o.r (unit z.1))
    (X.cutSymbol o.r (unit z.2))

/-- The formulas `J₁ = -(ia/(λ'q)) FG L` and `J₂ = -(1/(λλ'q²)) F U(G) L'`. -/
theorem currents_eq (z : Space × Space) (q : Event) :
    let θ := unit z.1
    let θ' := unit z.2
    let Q := Canonical.q X.phase q θ θ'
    let F : ℂ := X.f o.r q θ
    let G : ℂ := X.f o.r q θ'
    let UG : ℂ := NormalSlab.diff (E := Space) X.time (X.cutSymbol o.r θ') q
      ((0:ℝ),X.N q θ - Canonical.s X.phase q θ θ' • X.N q θ')
    o.current₁ z q = Canonical.complexVector
      (-(Complex.I * (((X.b q θ)⁻¹ : ℝ) : ℂ) / ((‖z.2‖ * Q : ℝ) : ℂ) * (F * G))) (X.L q θ) ∧
    o.current₂ z q = Canonical.complexVector
      (-(((1 / (‖z.1‖ * ‖z.2‖ * Q ^ 2) : ℝ) : ℂ) * (F * UG))) (X.L q θ') := ⟨rfl,rfl⟩

/-- In the opposite order both currents are evaluated anew, with the exchanged frequencies. -/
theorem currents_swap (z : Space × Space) (q : Event) :
    o.swap.current₁ z.swap q = Canonical.current₁ X.phase q (unit z.2) (unit z.1) ‖z.1‖
      (X.cutSymbol o.r (unit z.2)) (X.cutSymbol o.r (unit z.1)) ∧
    o.swap.current₂ z.swap q = Canonical.current₂ X.phase q (unit z.2) (unit z.1) ‖z.2‖ ‖z.1‖
      (X.cutSymbol o.r (unit z.2)) (X.cutSymbol o.r (unit z.1)) := ⟨rfl,rfl⟩

end PairChoice

/-- On the product of the two annular caps both radii are positive and `q < 0` on the closed slab.
Hence the two currents and their flux densities are smooth up to the time faces, and at every time,
in particular at `t = 0` and `t = S`, the flux densities are the values of `-c₊FG` and
`-C F U(G)`. -/
theorem ProductField.currents (h : ProductField κ X Xo Yo lo hi) (o : PairChoice X)
    {z : Space × Space} (hz : z ∈ o.annularCap 0 ×ˢ o.annularCap 1) :
    (0 < ‖z.1‖ ∧ 0 < ‖z.2‖ ∧ ∀ q : Event, q.1 ∈ Icc 0 S →
      Canonical.q X.phase q (unit z.1) (unit z.2) < 0) ∧
    (ContDiffOn ℝ ∞ (o.flux₁ z) (side (Icc 0 S) Space) ∧
      ContDiffOn ℝ ∞ (o.flux₂ z) (side (Icc 0 S) Space) ∧
      ContDiffOn ℝ ∞ (o.current₁ z) (side (Icc 0 S) Space) ∧
      ContDiffOn ℝ ∞ (o.current₂ z) (side (Icc 0 S) Space)) ∧
    ∀ q : Event, q.1 ∈ Icc 0 S →
      Canonical.clockFlux X.datum.slab q (o.current₁ z q) = -o.flux₁ z q ∧
      Canonical.clockFlux X.datum.slab q (o.current₂ z q) = -o.flux₂ z q := by
  have hr (m : Fin 2) {ξ : Space} (hξ : ξ ∈ o.annularCap m) : 0 < ‖ξ‖ :=
    (by positivity : (0:ℝ) < 2 ^ o.j / 2).trans_le hξ.1.1
  have hq (q : Event) (hq : q.1 ∈ Icc 0 S) := (h.q_neg o hq hz.1.2 hz.2.2).2.2
  exact ⟨⟨hr 0 hz.1,hr 1 hz.2,hq⟩,currents_smooth X.phase (X.cutSymbol_smooth _ _)
    (X.cutSymbol_smooth _ _) (fun q hq' => (hq q hq').ne) (hr 0 hz.1).ne' (hr 1 hz.2).ne',
    fun q hq' => Canonical.clockFlux_currents X.phase _ _ _ _ _ _ hq'⟩

/-- In the bulk the divergence of a spatial vector field `Y` is `n⁻¹ div (nY) = div Y + Y(log n)`.
On a time face it is the divergence of the slice. -/
theorem SignedPrefix.bulk_divergence (X : SignedPrefix C S η) {Y : Event → Space} {q : Event}
    (hq : q.1 ∈ Icc 0 S) (hY : Canonical.SliceDiff Y q) :
    (X.datum.slab.n q)⁻¹ * Canonical.sliceDiv X.datum.slab (fun q => X.datum.slab.n q • Y q) q =
      Canonical.sliceDiv X.datum.slab Y q +
        NormalSlab.diff X.time (fun q => Real.log (X.datum.slab.n q)) q ((0:ℝ),Y q) := by
  have h := Canonical.bulk_divergence (D := X.datum.slab) hq hY
  exact h.1.trans h.2

end Curvature.Aggregation
