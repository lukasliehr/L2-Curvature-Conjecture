import Curvature.Heat.Hermitian.Complexification
import Curvature.Heat.HermitianParts.Connection

/-!
# Complexifying the covariant derivative

The extension used in `st:fm039-1:closed-gradient-form` differentiates
the two original real sections. Its Leibniz and addition laws only need
pointwise differentiability. The tangent input remains real.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Curvature.Heat.Hermitian.Complexification

open Sobolev Complexified Plane.Fibre

variable {M E H : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]

def re (s : ∀ x, Fibres V x) (x : M) : V x := realPart _ (s x)

def im (s : ∀ x, Fibres V x) (x : M) : V x := imag (s x)

theorem differentiable_iff {s : ∀ x, Fibres V x} {x : M} :
    MDifferentiableAt I (I.prod 𝓘(ℝ,A × A)) (fun y => TotalSpace.mk' (A × A) y (s y)) x ↔
      MDifferentiableAt I (I.prod 𝓘(ℝ,A)) (fun y => TotalSpace.mk' A y (re s y)) x ∧
      MDifferentiableAt I (I.prod 𝓘(ℝ,A)) (fun y => TotalSpace.mk' A y (im s y)) x := by
  simp only [mdifferentiableAt_section, chart_apply, mdifferentiableAt_prod_module_iff,
    Function.comp_def, re, im]

variable (D : CovariantDerivative I A V)

/-- Apply the given connection in each of the two real summands. -/
def derivative (s : ∀ x, Fibres V x) (x : M) : TangentSpace I x →L[ℝ] Fibres V x :=
  (parts (V x)).symm.toContinuousLinearMap.comp ((D (re s) x).prod (D (im s) x))

omit [VectorBundle ℝ A V] in
theorem parts_derivative (s : ∀ x, Fibres V x) (x : M) (v : TangentSpace I x) :
    parts (V x) (derivative D s x v) = (D (re s) x v,D (im s) x v) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

def connection : CovariantDerivative I (A × A) (Fibres V) where
  toFun := derivative D
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      obtain ⟨hr,hi⟩ := differentiable_iff.mp hs
      obtain ⟨hr',hi'⟩ := differentiable_iff.mp ht
      have hre : re (s + t) = re s + re t := funext fun _ => map_add _ _ _
      have him : im (s + t) = im s + im t := funext fun _ => imag_add _ _
      refine ContinuousLinearMap.ext fun v => (parts (V x)).injective ?_
      rw [add_apply, map_add, parts_derivative, parts_derivative, parts_derivative, hre, him,
        D.isCovariantDerivativeOnUniv.add hr hr', D.isCovariantDerivativeOnUniv.add hi hi']
      rfl
    · intro s g x hs hg _
      obtain ⟨hr,hi⟩ := differentiable_iff.mp hs
      have hre : re (g • s) = g • re s :=
        funext fun y => congrArg Prod.fst ((parts (V y)).map_smul (g y) (s y))
      have him : im (g • s) = g • im s :=
        funext fun y => congrArg Prod.snd ((parts (V y)).map_smul (g y) (s y))
      refine ContinuousLinearMap.ext fun v => (parts (V x)).injective ?_
      rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul, map_smul, parts_derivative, parts_derivative, hre, him,
        D.isCovariantDerivativeOnUniv.leibniz hr hg, D.isCovariantDerivativeOnUniv.leibniz hi hg]
      rfl

theorem connection_apply (s : ∀ x, Fibres V x) (x : M) (v : TangentSpace I x) :
    connection D s x v = ofPair (D (re s) x v) (D (im s) x v) := rfl

/-- This extension agrees with the original connection on the real subbundle. -/
theorem connection_embed (s : ∀ x, V x) (x : M) (v : TangentSpace I x) :
    connection D (fun y => embed (s y)) x v = embed (D s x v) := by
  have hre : re (fun y => embed (s y)) = s := funext fun _ => realPart_embed _
  have him : im (fun y => embed (s y)) = 0 := by
    funext y
    simpa [ofPair, im] using imag_ofPair (s y) 0
  rw [connection_apply, hre, him, D.zero]
  simp [ofPair]

omit [∀ x, FiniteDimensional ℝ (V x)] in
private theorem sub_const {s t : ∀ x, V x} {x : M}
    (hs : ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun y => TotalSpace.mk' A y (s y)))
    (ht : ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun y => TotalSpace.mk' A y (t y))) (a b : ℝ) :
    D (a • s - b • t) x = a • D s x - b • D t x := by
  have h₁ := (hs.const_smul_section (a := a)).mdifferentiable (by simp) x
  have h₂ := (ht.const_smul_section (a := b)).mdifferentiable (by simp) x
  rw [← D.isCovariantDerivativeOnUniv.smul_const a (hs.mdifferentiable (by simp) x),
    ← D.isCovariantDerivativeOnUniv.smul_const b (ht.mdifferentiable (by simp) x)]
  apply eq_sub_of_add_eq
  rw [← D.isCovariantDerivativeOnUniv.add (mdifferentiableAt_sub_section h₁ h₂) h₂, sub_add_cancel]

theorem complex : ComplexConnection (connection D) := by
  intro c s hs x v
  obtain ⟨hr,hi⟩ := (smooth_iff A V I s).mp hs
  change ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun y => TotalSpace.mk' A y (re s y)) at hr
  change ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun y => TotalSpace.mk' A y (im s y)) at hi
  have hre : re (c • s) = c.re • re s - c.im • im s := funext fun _ => real_smul _ _
  have him : im (c • s) = c.re • im s + c.im • re s := funext fun _ => imag_smul _ _
  rw [connection_apply, connection_apply, smul_pair, hre, him, sub_const D hr hi,
    D.isCovariantDerivativeOnUniv.add
      ((hi.const_smul_section (a := c.re)).mdifferentiable (by simp) x)
      ((hr.const_smul_section (a := c.im)).mdifferentiable (by simp) x),
    D.isCovariantDerivativeOnUniv.smul_const c.re (hi.mdifferentiable (by simp) x),
    D.isCovariantDerivativeOnUniv.smul_const c.im (hr.mdifferentiable (by simp) x)]
  rfl

end Curvature.Heat.Hermitian.Complexification
