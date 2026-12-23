import Curvature.AngularCutoff.Weights
import Curvature.FIO.Face.Cutoff
import Curvature.FIO.Face.ShearSquare

/-!
# The pointwise source and its differentiated formula

Lemma `st:fd140-1:source-formula`. Let `f = C₀τA(b)` with a polynomial `A`. The transport equations
`Lb = -bd` and `Lτ = -J_χ - dτ` give `Lf + ϖdf = -C₀A(b)J_χ - C₀W(b)dτ + C₁A(b)τ` with
`W = A + sA' - ϖA`. The slice gradient of the right side is computed for all polynomials `A,W`.
For `A = A_p`, `ϖ = 0` one has `W = V_p`. The parameter `ϖ` serves `st:p1-source:derivative`.
-/

open Module Set Manifold IsManifold Polynomial
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open AngularCutoff
open Dispersive.Rays (joint_d joint_tau)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab function_contDiff ordinaryLength)
open Slab (side)

/-! ### Derivatives on a slice and on the slab -/

section Calculus
variable {J : Time.Domain} {D : NormalSlab J Space Space} {p : ℝ × Space}

/-- The slice gradient through the derivative of the restriction to the slice. -/
theorem grad_of_slice {f : ℝ × Space → ℝ} {F : Space →L[ℝ] ℝ}
    (h : HasFDerivAt (fun x => f (p.1,x)) F p.2) : D.grad p f = (D.slice p).inverse F := by
  rw [PhaseSlab.grad_eq,h.fderiv]

/-- The slice gradient depends only on the values on the slice. -/
theorem grad_congr {f g : ℝ × Space → ℝ} (h : ∀ x, f (p.1,x) = g (p.1,x)) :
    D.grad p f = D.grad p g := by
  rw [PhaseSlab.grad_eq,PhaseSlab.grad_eq,show (fun x => f (p.1,x)) = fun x => g (p.1,x) from
    funext h]

variable {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f) (hp : p.1 ∈ J.carrier)
include hf hp

theorem slice_derivative :
    HasFDerivAt (fun x => f (p.1,x)) (fderiv ℝ (fun x => f (p.1,x)) p.2) p.2 :=
  ((PositivePhase.slice_smooth hf hp).contDiff.differentiable (by simp) p.2).hasFDerivAt

theorem slab_derivative : HasFDerivWithinAt f (diff J f p) (side J.carrier Space) p :=
  ((function_contDiff hf).differentiableOn (by simp) p ⟨hp,mem_univ _⟩).hasFDerivWithinAt

end Calculus

section Source
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (χ₀ : Space → ℝ)

local notation "Jt" => Time.Domain.closedInterval B.pos

/-- The density `f = C₀τA(b)`. -/
def cutTau (A : ℝ[X]) (q : ℝ × Space) : ℝ :=
  cutoff₀ χ₀ q * PhaseSlab.tau B.phase q θ * A.eval (B.phase.b q θ)

/-- The derivative `Lf` of the density along the outgoing null vector. -/
def cutTauRate (A : ℝ[X]) (q : ℝ × Space) : ℝ :=
  diff Jt (cutTau B θ χ₀ A) q (B.phase.L q θ)

/-- The expression `-C₀A(b)J_χ - C₀W(b)dτ + C₁A(b)τ`. -/
def source (A W : ℝ[X]) (q : ℝ × Space) : ℝ :=
  -(cutoff₀ χ₀ q * A.eval (B.phase.b q θ) * shearSquare B θ q) -
    cutoff₀ χ₀ q * W.eval (B.phase.b q θ) * (B.phase.jet q θ).d * PhaseSlab.tau B.phase q θ +
      cutoff₁ B θ χ₀ q * A.eval (B.phase.b q θ) * PhaseSlab.tau B.phase q θ

variable {B θ χ₀} {p : ℝ × Space} (hχ : ContDiff ℝ ∞ χ₀) (hp : p.1 ∈ Icc 0 S)

theorem lapse_smooth : SmoothFunction Jt Space fun q => B.phase.b q θ :=
  PhaseSlab.joint_slab PhaseSlab.joint_b (mem_univ θ)

theorem nonaffinity_smooth : SmoothFunction Jt Space fun q => (B.phase.jet q θ).d :=
  PhaseSlab.joint_slab joint_d (mem_univ θ)

theorem expansion_smooth : SmoothFunction Jt Space fun q => PhaseSlab.tau B.phase q θ :=
  PhaseSlab.joint_slab joint_tau (mem_univ θ)

include hχ hp

/-- The transport of the density. -/
theorem cutTau_rate (A : ℝ[X]) (ϖ : ℝ) :
    cutTauRate B θ χ₀ A p + ϖ * ((B.phase.jet p θ).d * cutTau B θ χ₀ A p) =
      source B θ χ₀ A (A + Polynomial.X * derivative A - Polynomial.C ϖ * A) p := by
  have hu : UniqueDiffWithinAt ℝ (side (Jt).carrier Space) p :=
    Buffer.side_unique Jt p ⟨hp,mem_univ _⟩
  have h₀ := slab_derivative (cutoff₀_smooth (B := B) hχ) hp
  have h₁ := slab_derivative (expansion_smooth (B := B) (θ := θ)) hp
  have h₂ := slab_derivative (lapse_smooth (B := B) (θ := θ)) hp
  have h₃ := (A.hasDerivAt (B.phase.b p θ)).comp_hasFDerivWithinAt p h₂
  have h := ((h₀.mul h₁).mul h₃).fderivWithin hu
  have h₄ : cutTauRate B θ χ₀ A p = cutoff₀ χ₀ p * PhaseSlab.tau B.phase p θ *
      ((derivative A).eval (B.phase.b p θ) *
        diff Jt (fun q => B.phase.b q θ) p (B.phase.L p θ)) +
      A.eval (B.phase.b p θ) * (cutoff₀ χ₀ p *
        diff Jt (fun q => PhaseSlab.tau B.phase q θ) p (B.phase.L p θ) +
          PhaseSlab.tau B.phase p θ * cutoff₁ B θ χ₀ p) :=
    congrArg (fun L => L (B.phase.L p θ)) h
  rw [h₄,Buffer.outgoing_lapse B.phase θ hp,expansion_square hp,cutTau,source]
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C]
  ring

/-- The slice gradient of the source for arbitrary polynomial factors. -/
theorem source_gradient (A W : ℝ[X]) :
    B.slab.grad p (source B θ χ₀ A W) =
      -((A.eval (B.phase.b p θ) * shearSquare B θ p) • B.slab.grad p (cutoff₀ χ₀)) -
      (cutoff₀ χ₀ p * A.eval (B.phase.b p θ)) • B.slab.grad p (shearSquare B θ) -
      (cutoff₀ χ₀ p * (derivative A).eval (B.phase.b p θ) * shearSquare B θ p) •
        B.slab.grad p (fun q => B.phase.b q θ) -
      (W.eval (B.phase.b p θ) * (B.phase.jet p θ).d * PhaseSlab.tau B.phase p θ) •
        B.slab.grad p (cutoff₀ χ₀) -
      (cutoff₀ χ₀ p * W.eval (B.phase.b p θ)) •
        (PhaseSlab.tau B.phase p θ • B.slab.grad p (fun q => (B.phase.jet q θ).d) +
          (B.phase.jet p θ).d • B.slab.grad p fun q => PhaseSlab.tau B.phase q θ) -
      (cutoff₀ χ₀ p * (derivative W).eval (B.phase.b p θ) * (B.phase.jet p θ).d *
        PhaseSlab.tau B.phase p θ) • B.slab.grad p (fun q => B.phase.b q θ) +
      (A.eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ) • B.slab.grad p (cutoff₁ B θ χ₀) +
      (cutoff₁ B θ χ₀ p * A.eval (B.phase.b p θ)) •
        B.slab.grad p (fun q => PhaseSlab.tau B.phase q θ) +
      (cutoff₁ B θ χ₀ p * (derivative A).eval (B.phase.b p θ) * PhaseSlab.tau B.phase p θ) •
        B.slab.grad p (fun q => B.phase.b q θ) := by
  have h₀ := slice_derivative (cutoff₀_smooth (B := B) hχ) hp
  have h₁ := slice_derivative (cutoff₁_smooth (B := B) (θ := θ) hχ) hp
  have hJ := slice_derivative (shearSquare_smooth (B := B) (θ := θ)) hp
  have hd := slice_derivative (nonaffinity_smooth (B := B) (θ := θ)) hp
  have hτ := slice_derivative (expansion_smooth (B := B) (θ := θ)) hp
  have hb := slice_derivative (lapse_smooth (B := B) (θ := θ)) hp
  have hA := (A.hasDerivAt (B.phase.b p θ)).comp_hasFDerivAt p.2 hb
  have hW := (W.hasDerivAt (B.phase.b p θ)).comp_hasFDerivAt p.2 hb
  have h := (((h₀.mul hA).mul hJ).neg.sub (((h₀.mul hW).mul hd).mul hτ)).add
    ((h₁.mul hA).mul hτ)
  refine (grad_of_slice (D := B.slab) (f := source B θ χ₀ A W) h).trans ?_
  simp only [PhaseSlab.grad_eq,map_add,map_sub,map_neg,map_smul,Pi.mul_apply,Function.comp_apply,
    Prod.mk.eta]
  module

omit hp in
/-- The gradient of the shifted source `Lf + ϖdf` is the gradient of its closed expression. -/
theorem cutTau_rate_gradient (A : ℝ[X]) (ϖ : ℝ) (hp : p.1 ∈ Icc 0 S) :
    B.slab.grad p (fun q => cutTauRate B θ χ₀ A q +
      ϖ * ((B.phase.jet q θ).d * cutTau B θ χ₀ A q)) =
        B.slab.grad p (source B θ χ₀ A
          (A + Polynomial.X * derivative A - Polynomial.C ϖ * A)) :=
  grad_congr fun x => cutTau_rate (p := (p.1,x)) hχ hp A ϖ

/-- **Lemma** `st:fd140-1:source-formula`. Let `C₀ = χ₀(x)`, `C₁ = LC₀`, `J_χ = |χ̃|²` and
`f = C₀τA_p(b)`, where `A_p(s) = (s-1)^p` and `V_p = A_p + sA_p'`. Then `C₁ = NC₀`, and the next two
identities are the source formula for `Lf` and its slice gradient. The last bound is
`|∇J_χ| ≤ 2|χ||∇χ̃|`. All statements hold on the closed slab. -/
theorem source_formula (m : ℕ) :
    let A : ℝ[X] := Weights.lapse m
    let V : ℝ[X] := Weights.volume m
    let b := B.phase.b p θ
    let d := (B.phase.jet p θ).d
    let τ := PhaseSlab.tau B.phase p θ
    let J := shearSquare B θ p
    let C₀ := cutoff₀ χ₀ p
    let C₁ := cutoff₁ B θ χ₀ p
    let gb := B.slab.grad p fun q => B.phase.b q θ
    let gd := B.slab.grad p fun q => (B.phase.jet q θ).d
    let gτ := B.slab.grad p fun q => PhaseSlab.tau B.phase q θ
    let gJ := B.slab.grad p (shearSquare B θ)
    let g₀ := B.slab.grad p (cutoff₀ χ₀)
    let g₁ := B.slab.grad p (cutoff₁ B θ χ₀)
    C₁ = diff Jt (cutoff₀ χ₀) p (B.phase.N p θ) ∧
    cutTauRate B θ χ₀ A p = -(C₀ * A.eval b * J) - C₀ * V.eval b * d * τ + C₁ * A.eval b * τ ∧
    B.slab.grad p (cutTauRate B θ χ₀ A) =
      -((A.eval b * J) • g₀) - (C₀ * A.eval b) • gJ - (C₀ * (derivative A).eval b * J) • gb -
      (V.eval b * d * τ) • g₀ - (C₀ * V.eval b) • (τ • gd + d • gτ) -
      (C₀ * (derivative V).eval b * d * τ) • gb + (A.eval b * τ) • g₁ + (C₁ * A.eval b) • gτ +
      (C₁ * (derivative A).eval b * τ) • gb ∧
    B.slab.length p gJ ≤ 2 * ordinaryLength B.phase θ .chi p * gradChiLength B θ p := by
  intro A V b d τ J C₀ C₁ gb gd gτ gJ g₀ g₁
  have h (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) :
      cutTauRate B θ χ₀ A q = source B θ χ₀ A V q := by
    have h := cutTau_rate (B := B) (θ := θ) hχ hq A 0
    rw [zero_mul,add_zero,map_zero,zero_mul,sub_zero] at h
    exact h
  refine ⟨(cutoff₁_eq hχ hp).1,h p hp,?_,shearSquare_gradient hp⟩
  exact (grad_congr fun x => h (p.1,x) hp).trans (source_gradient hχ hp A V)

end Source
end Curvature.FIO.Face
