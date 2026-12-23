import Curvature.Aggregation.AngularProducts.Currents
import Curvature.Aggregation.OrientedGram.ProductFlux
import Curvature.Aggregation.SignedPrefix.Wave
import Curvature.Optical.Buffer.Angular.ShearGradient
import Mathlib.Analysis.Calculus.VectorField

/-!
# The two null currents on the closed product slab

For Lemma `st:p1-adjoint:identity`. On a product slab over `ℝ³` two angles `ω, ω'` with radii
`λ, λ'` have the phase `Φ = λu_ω - λ'u_ω'`, and `LΦ = λ'a'q`, `L'Φ = -λaq`. For smooth complex
functions `F, G` the currents `J₁ = -c₊FG L` and `J₂ = -C F U(G) L'` satisfy
`Div₄(e^{iΦ}J_j) = e^{iΦ}(H_j - B_j)` at every point of the closed slab, with one-sided derivatives
at the two faces. Here `H₁ = aa'FG`, `H₂ = c₊F U(G)`, and `B₁, B₂` are the sums of the five and of
the six terms of the lemma. The bracket `[L',U]` is the coordinate Lie bracket of the slab.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Slab (side)
open VectorField (lieBracketWithin)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-! ### One-sided calculus in the global chart -/

section Rules

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ ψ : Event → ℝ} {f g : Event → ℂ}
    {q : Event} (hq : q ∈ side J.carrier Space)
include hq

theorem point_differentiable {f : Event → W} (hf : ContDiffOn ℝ ∞ f (side J.carrier Space)) :
    DifferentiableWithinAt ℝ f (side J.carrier Space) q :=
  (hf q hq).differentiableWithinAt (by simp)

/-- The product rule for complex functions. -/
theorem deriv_product (hf : DifferentiableWithinAt ℝ f (side J.carrier Space) q)
    (hg : DifferentiableWithinAt ℝ g (side J.carrier Space) q) (v : ℝ × Space) :
    diff J (fun p => f p * g p) q v = f q * diff J g q v + diff J f q v * g q := by
  refine (DFunLike.congr_fun (fderivWithin_fun_mul (Buffer.side_unique J q hq) hf hg) v).trans ?_
  change f q * diff J g q v + g q * diff J f q v = _
  rw [mul_comm (g q)]

omit hq in
theorem complex_differentiable (hφ : DifferentiableWithinAt ℝ φ (side J.carrier Space) q) :
    DifferentiableWithinAt ℝ (fun p => (φ p : ℂ)) (side J.carrier Space) q :=
  Complex.ofRealCLM.differentiableAt.comp_differentiableWithinAt q hφ

theorem deriv_real (hφ : DifferentiableWithinAt ℝ φ (side J.carrier Space) q) (v : ℝ × Space) :
    diff J (fun p => (φ p : ℂ)) q v = (diff J φ q v : ℂ) :=
  DFunLike.congr_fun ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt q
    hφ.hasFDerivWithinAt).fderivWithin (Buffer.side_unique J q hq)) v

/-- The derivative of the oscillating factor `e^{iφ}`. -/
theorem factor_deriv (hφ : DifferentiableWithinAt ℝ φ (side J.carrier Space) q) (v : ℝ × Space) :
    diff J (fun p => Complex.exp (Complex.I * (φ p : ℂ))) q v =
      Complex.exp (Complex.I * (φ q : ℂ)) * (Complex.I * (diff J φ q v : ℂ)) := by
  have h₁ : HasFDerivWithinAt (fun p => (φ p : ℂ)) (Complex.ofRealCLM.comp (diff J φ q))
      (side J.carrier Space) q := Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt q
    hφ.hasFDerivWithinAt
  exact DFunLike.congr_fun ((h₁.const_mul Complex.I).cexp.fderivWithin
    (Buffer.side_unique J q hq)) v

theorem deriv_inverse (hφ : DifferentiableWithinAt ℝ φ (side J.carrier Space) q) (h₀ : φ q ≠ 0)
    (v : ℝ × Space) : diff J (fun p => (φ p)⁻¹) q v = -((φ q ^ 2)⁻¹ * diff J φ q v) := by
  refine (DFunLike.congr_fun (((hasDerivAt_inv h₀).comp_hasFDerivWithinAt q
    hφ.hasFDerivWithinAt).fderivWithin (Buffer.side_unique J q hq)) v).trans ?_
  change -(φ q ^ 2)⁻¹ * diff J φ q v = _
  ring

theorem deriv_product_real (hφ : DifferentiableWithinAt ℝ φ (side J.carrier Space) q)
    (hψ : DifferentiableWithinAt ℝ ψ (side J.carrier Space) q) (v : ℝ × Space) :
    diff J (fun p => φ p * ψ p) q v = φ q * diff J ψ q v + diff J φ q v * ψ q := by
  refine (DFunLike.congr_fun (fderivWithin_fun_mul (Buffer.side_unique J q hq) hφ hψ) v).trans ?_
  change φ q * diff J ψ q v + ψ q * diff J φ q v = _
  rw [mul_comm (ψ q)]

theorem deriv_const_mul (c : ℂ) (hf : DifferentiableWithinAt ℝ f (side J.carrier Space) q)
    (v : ℝ × Space) : diff J (fun p => c * f p) q v = c * diff J f q v :=
  DFunLike.congr_fun ((hf.hasFDerivWithinAt.const_mul c).fderivWithin
    (Buffer.side_unique J q hq)) v

end Rules

/-! ### The divergence of a complexified field -/

/-- The divergence of a complexified field, given by its real and its imaginary part. -/
def complexDivergence (D : NormalSlab J Space Space) (Y : Event → (ℝ × Space) × (ℝ × Space))
    (q : Event) : ℂ :=
  Coarea.complexPart (D.currentDivergence (fun p => (Y p).1) q)
    (D.currentDivergence (fun p => (Y p).2) q)

/-- `div (zY) = z div Y + Y(z)` for a complex function `z`, also at the two faces. -/
theorem complexDivergence_smul {z : Event → ℂ} {Y : Event → ℝ × Space} {q : Event}
    (hz : ContDiffOn ℝ ∞ z (side J.carrier Space)) (hY : SmoothVector J Y)
    (hq : q ∈ side J.carrier Space) :
    complexDivergence D (fun p => Canonical.complexVector (z p) (Y p)) q =
      z q * D.currentDivergence Y q + diff J z q (Y q) := by
  have hd := ((hz q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hu := Buffer.side_unique J q hq
  have h₁ : diff J (fun p => (z p).re) q (Y q) = (diff J z q (Y q)).re :=
    DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt q hd).fderivWithin hu) _
  have h₂ : diff J (fun p => (z p).im) q (Y q) = (diff J z q (Y q)).im :=
    DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt q hd).fderivWithin hu) _
  have hr : SmoothFunction J Space fun p => (z p).re :=
    Buffer.function_of_contDiff (Complex.reCLM.contDiff.comp_contDiffOn hz)
  have hi : SmoothFunction J Space fun p => (z p).im :=
    Buffer.function_of_contDiff (Complex.imCLM.contDiff.comp_contDiffOn hz)
  change Coarea.complexPart (D.currentDivergence (fun p => (z p).re • Y p) q)
    (D.currentDivergence (fun p => (z p).im • Y p) q) = _
  rw [D.divergence_smul hr hY hq.1,D.divergence_smul hi hY hq.1,h₁,h₂,Coarea.complexPart_add,
    Coarea.complexPart_mul,Coarea.complexPart_self]

/-! ### The pair of null directions -/

variable (P : SpherePhase D) {θ θ' : Sphere} {l l' : ℝ} {q : Event}

/-- `div L = τ + L(log b) = τ - d`. -/
theorem null_divergence_value (θ : Sphere) (hq : q.1 ∈ J.carrier) :
    D.currentDivergence (fun p => P.L p θ) q =
      PhaseSlab.tau P q θ + diff J (fun p => Real.log (P.b p θ)) q (P.L q θ) ∧
    diff J (fun p => Real.log (P.b p θ)) q (P.L q θ) = -(P.jet q θ).d := by
  refine ⟨?_,?_⟩
  · rw [currentDivergence,Chart.traceL_apply]
    exact null_divergence P θ hq
  · have hb : P.b q θ ≠ 0 := (P.b_pos hq (mem_univ θ)).ne'
    have h₁ := ((Buffer.lapse_contDiff P θ q ⟨hq,mem_univ _⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
    have h₂ : diff J (fun p => Real.log (P.b p θ)) q (P.L q θ) =
        (P.b q θ)⁻¹ * diff J (fun p => P.b p θ) q (P.L q θ) :=
      DFunLike.congr_fun ((h₁.log hb).fderivWithin
        (Buffer.side_unique J q ⟨hq,mem_univ _⟩)) _
    rw [h₂,Buffer.outgoing_lapse P θ hq]
    field_simp

/-- `L = L' + U + qN'` and `L' = L + V + qN`. -/
theorem null_exchange (q : Event) (θ θ' : Sphere) :
    P.L q θ = P.L q θ' + ((0:ℝ),Canonical.U P q θ θ') +
      Canonical.q P q θ θ' • ((0:ℝ),PhaseSlab.normal P q θ') ∧
    P.L q θ' = P.L q θ + ((0:ℝ),Canonical.V P q θ θ') +
      Canonical.q P q θ θ' • ((0:ℝ),PhaseSlab.normal P q θ) := by
  have h (θ : Sphere) : P.L q θ = ((D.n q)⁻¹,PhaseSlab.normal P q θ) :=
    Prod.ext (add_zero _) (zero_add _)
  rw [h,h]
  constructor
  · refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add,Prod.smul_snd,Canonical.U,Canonical.q]
      module
  · refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add,Prod.smul_snd,Canonical.V,Canonical.q]
      module

theorem phase_contDiff (θ θ' : Sphere) (l l' : ℝ) :
    ContDiffOn ℝ ∞ (fun p => Canonical.Φ P p θ θ' l l') (side J.carrier Space) :=
  (contDiffOn_const.mul (Buffer.function_contDiff (PhaseSlab.smooth_phase P (mem_univ θ)))).sub
    (contDiffOn_const.mul (Buffer.function_contDiff (PhaseSlab.smooth_phase P (mem_univ θ'))))

/-- `LΦ = λ'a'q` and `L'Φ = -λaq` on the closed slab. -/
theorem phase_rays (hq : q.1 ∈ J.carrier) :
    diff J (fun p => Canonical.Φ P p θ θ' l l') q (P.L q θ) =
      l' * Canonical.a P q θ' * Canonical.q P q θ θ' ∧
    diff J (fun p => Canonical.Φ P p θ θ' l l') q (P.L q θ') =
      -(l * Canonical.a P q θ * Canonical.q P q θ θ') := by
  have hs : q ∈ side J.carrier Space := ⟨hq,mem_univ _⟩
  have hu := Buffer.side_unique J q hs
  have hd (θ : Sphere) := (((Buffer.function_contDiff (PhaseSlab.smooth_phase P (mem_univ θ))) q
    hs).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h (v : ℝ × Space) : diff J (fun p => Canonical.Φ P p θ θ' l l') q v =
      l * diff J (P.phase θ) q v - l' * diff J (P.phase θ') q v :=
    DFunLike.congr_fun ((((hd θ).const_mul l).sub ((hd θ').const_mul l')).fderivWithin hu) v
  have hL (θ : Sphere) : P.L q θ = ((D.n q)⁻¹,PhaseSlab.normal P q θ) :=
    Prod.ext (add_zero _) (zero_add _)
  have hn := (D.positive q.1 hq q.2).ne'
  have hm (θ θ' : Sphere) : D.metric q (P.L q θ) (P.L q θ') = Canonical.q P q θ θ' := by
    rw [hL,hL,PhaseSlab.metric_slice]
    change -(D.n q) ^ 2 * (D.n q)⁻¹ * (D.n q)⁻¹ + Canonical.s P q θ θ' = _
    rw [Canonical.q]
    field_simp
    ring
  have hc : Canonical.q P q θ' θ = Canonical.q P q θ θ' := by
    rw [← hm,← hm]
    exact (P.laws hq (mem_univ θ)).symm _ _
  constructor
  · rw [h,PhaseSlab.du_L P hq (mem_univ θ),PhaseSlab.du_pair P hq (mem_univ θ'),hm,hc,Canonical.a]
    ring
  · rw [h,PhaseSlab.du_L P hq (mem_univ θ'),PhaseSlab.du_pair P hq (mem_univ θ),hm,Canonical.a]
    ring

/-- The bracket `[L',U]` of the coordinate fields on the slab. -/
def bracket (q : Event) (θ θ' : Sphere) : ℝ × Space :=
  lieBracketWithin ℝ (fun p => P.L p θ') (fun p => ((0:ℝ),Canonical.U P p θ θ'))
    (side J.carrier Space) q

/-- `L'(U(G)) = U(L'G) + [L',U]G` for a smooth function, also at the two faces. -/
theorem bracket_deriv {G : Event → ℂ} (hG : ContDiffOn ℝ ∞ G (side J.carrier Space))
    (hq : q ∈ side J.carrier Space) :
    diff J (fun p => Canonical.pairD P p θ θ' G) q (P.L q θ') =
      Canonical.pairD P q θ θ' (fun p => diff J G p (P.L p θ')) +
        diff J G q (bracket P q θ θ') := by
  have hU : ContDiffOn ℝ ∞ (fun p => ((0:ℝ),Canonical.U P p θ θ')) (side J.carrier Space) :=
    contDiffOn_const.prodMk (pair_fields_smooth P θ θ').2.1
  have hL : ContDiffOn ℝ ∞ (fun p => P.L p θ') (side J.carrier Space) :=
    Buffer.vector_contDiff (P.smooth_L (mem_univ θ'))
  have h := VectorField.fderivWithin_apply_lieBracket (𝕜 := ℝ) (hG q hq)
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    (Buffer.side_unique J) (side_dense J Space hq) hq
      ((hU q hq).differentiableWithinAt (by simp)) ((hL q hq).differentiableWithinAt (by simp))
  exact eq_add_of_sub_eq' h.symm

/-- The logarithmic derivatives of the coefficients: `v(c₊) = c₊(-v(log b) - v(q)/q)` and
`v(C) = -2C v(q)/q`. -/
theorem coefficient_derivs (hq : q ∈ side J.carrier Space) (h₀ : Canonical.q P q θ θ' ≠ 0)
    (v : ℝ × Space) :
    diff J (fun p => Canonical.cPlus P p θ θ' l') q v = Canonical.cPlus P q θ θ' l' *
      ((-diff J (fun p => Real.log (P.b p θ)) q v -
        diff J (fun p => Canonical.q P p θ θ') q v / Canonical.q P q θ θ' : ℝ) : ℂ) ∧
    diff J (fun p => (Canonical.cPair P p θ θ' l l' : ℂ)) q v =
      (Canonical.cPair P q θ θ' l l' : ℂ) *
        ((-(2 * diff J (fun p => Canonical.q P p θ θ') q v / Canonical.q P q θ θ') : ℝ) : ℂ) := by
  obtain ⟨-,-,hQ,ha⟩ := pair_fields_smooth P θ θ'
  have hQ' := point_differentiable hq hQ
  have ha' := point_differentiable hq ha
  have hi : DifferentiableWithinAt ℝ (fun p => (Canonical.q P p θ θ')⁻¹) (side J.carrier Space) q :=
    hQ'.inv h₀
  have h₁ : diff J (fun p => Canonical.a P p θ) q v =
      -(Canonical.a P q θ * diff J (fun p => Real.log (P.b p θ)) q v) :=
    inverse_lapse_deriv P θ hq.1 v
  have h₂ := deriv_inverse hq hQ' h₀ v
  constructor
  · have e : (fun p => Canonical.cPlus P p θ θ' l') = fun p => Complex.I * (l' : ℂ)⁻¹ *
        ((Canonical.a P p θ * (Canonical.q P p θ θ')⁻¹ : ℝ) : ℂ) := by
      funext p
      rw [Canonical.cPlus]
      push_cast
      rw [div_eq_mul_inv,mul_inv]
      ring
    have h₃ : DifferentiableWithinAt ℝ (fun p => Canonical.a P p θ * (Canonical.q P p θ θ')⁻¹)
        (side J.carrier Space) q := ha'.mul hi
    have h₄ : diff J (fun p => Canonical.a P p θ * (Canonical.q P p θ θ')⁻¹) q v =
        Canonical.a P q θ * (Canonical.q P q θ θ')⁻¹ *
          (-diff J (fun p => Real.log (P.b p θ)) q v -
            diff J (fun p => Canonical.q P p θ θ') q v / Canonical.q P q θ θ') := by
      rw [deriv_product_real hq ha' hi,h₁,h₂]
      field_simp
      ring
    rw [congrFun e q,e,deriv_const_mul hq _ (complex_differentiable h₃),deriv_real hq h₃,h₄,
      Complex.ofReal_mul,← mul_assoc]
  · have e : (fun p => (Canonical.cPair P p θ θ' l l' : ℂ)) = fun p => ((l * l')⁻¹ : ℂ) *
        (((Canonical.q P p θ θ')⁻¹ * (Canonical.q P p θ θ')⁻¹ : ℝ) : ℂ) := by
      funext p
      rw [Canonical.cPair]
      push_cast
      rw [one_div,mul_inv,sq,mul_inv (Canonical.q P p θ θ' : ℂ)]
    have h₃ : DifferentiableWithinAt ℝ (fun p => (Canonical.q P p θ θ')⁻¹ *
        (Canonical.q P p θ θ')⁻¹) (side J.carrier Space) q := hi.mul hi
    have h₄ : diff J (fun p => (Canonical.q P p θ θ')⁻¹ * (Canonical.q P p θ θ')⁻¹) q v =
        (Canonical.q P q θ θ')⁻¹ * (Canonical.q P q θ θ')⁻¹ *
          -(2 * diff J (fun p => Canonical.q P p θ θ') q v / Canonical.q P q θ θ') := by
      rw [deriv_product_real hq hi hi,h₂]
      field_simp
      ring
    rw [congrFun e q,e,deriv_const_mul hq _ (complex_differentiable h₃),deriv_real hq h₃,h₄,
      Complex.ofReal_mul,← mul_assoc]

end Curvature.Aggregation.OrientedGram
