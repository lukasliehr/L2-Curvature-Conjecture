import Curvature.Sharp.Frame.Omega
import Curvature.Heat.Setting
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The tensor connection in the chosen frame

The array connection is a genuine smooth real metric connection on
the trivial list bundle. Its skew term has the same sign for all
slots because the upper tensor slots have been lowered in the
orthonormal frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

open Bundle Manifold
open scoped Bundle Manifold

namespace Leaf
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)

variable {r : ℕ}

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

def matrix (x : X) (v : ListSpace r) : X →L[ℝ] ListSpace r :=
  LinearMap.toContinuousLinearMap {
    toFun w := L.correction x w v
    map_add' a b := by
      apply PiLp.ext
      intro i
      have hh (j k) : L.omega x (a+b) j k = L.omega x a j k + L.omega x b j k := by
        change (L.P.g x).flip (L.e x j) (L.linearGradient x k (a+b)) = _
        rw [map_add,map_add]
        rfl
      simp only [correction,Slot.action_apply,hh,add_mul,Finset.sum_add_distrib,PiLp.add_apply]
    map_smul' t a := by
      apply PiLp.ext
      intro i
      have hh (j k) : L.omega x (t • a) j k = t * L.omega x a j k := by
        change (L.P.g x).flip (L.e x j) (L.linearGradient x k (t • a)) = _
        rw [map_smul,map_smul]
        rfl
      simp only [correction,Slot.action_apply,hh,mul_assoc,Finset.mul_sum,
        PiLp.smul_apply,RingHom.id_apply,smul_eq_mul] }

def coefficients (r : ℕ) (x : X) : ListSpace r →L[ℝ] X →L[ℝ] ListSpace r :=
  LinearMap.toContinuousLinearMap {
    toFun := L.matrix x
    map_add' a b := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change L.correction x v (a+b) i = L.correction x v a i + L.correction x v b i
      simp only [correction,Slot.action_apply,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' t a := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change L.correction x v (t • a) i = t * L.correction x v a i
      simp only [correction,Slot.action_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
        mul_left_comm] }

theorem coefficients_apply (x : X) (z : ListSpace r) (v : X) :
    L.coefficients r x z v = L.correction x v z := rfl

theorem coefficients_smooth (r : ℕ) : ContDiff ℝ ∞ (L.coefficients r) := by
  refine contDiff_clm_apply_iff.mpr fun z => contDiff_clm_apply_iff.mpr fun v =>
    (contDiff_piLp 2).mpr fun w => ?_
  simp only [L.coefficients_apply,correction,Slot.action_apply]
  exact ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    (L.omega_smooth v _ _).mul contDiff_const

def derivative (f : X → ListSpace r) (x : X) : X →L[ℝ] ListSpace r :=
  fderiv ℝ f x - L.coefficients r x (f x)

theorem derivative_apply (f : X → ListSpace r) (x v : X) :
    L.derivative f x v = fderiv ℝ f x v - L.correction x v (f x) := rfl

theorem derivative_smooth {f : X → ListSpace r} {U : Set X} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (L.derivative f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).sub
    ((L.coefficients_smooth r).contDiffOn.clm_apply hf)

abbrev Fibres (r : ℕ) := Bundle.Trivial X (ListSpace r)
local notation "I" => 𝓘(ℝ,X)

theorem differentiable_iff {s : ∀ x, Fibres r x} {x : X} :
    MDifferentiableAt I ((I).prod 𝓘(ℝ,ListSpace r))
      (fun y => TotalSpace.mk' (ListSpace r) y (s y)) x ↔
      DifferentiableAt ℝ (show X → ListSpace r from s) x := by
  rw [mdifferentiableAt_section I s]
  exact mdifferentiableAt_iff_differentiableAt

theorem regular_iff {s : ∀ x, Fibres r x} {x : X} :
    ContMDiffAt I ((I).prod 𝓘(ℝ,ListSpace r)) ∞
      (fun y => TotalSpace.mk' (ListSpace r) y (s y)) x ↔
      ContDiffAt ℝ ∞ (show X → ListSpace r from s) x := by
  rw [contMDiffAt_section]
  exact contMDiffAt_iff_contDiffAt

def connection (r : ℕ) : CovariantDerivative I (ListSpace r) (Fibres r) where
  toFun s := L.derivative s
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      let f : X → ListSpace r := s
      let g : X → ListSpace r := t
      have hf : DifferentiableAt ℝ f x := differentiable_iff.mp hs
      have hg : DifferentiableAt ℝ g x := differentiable_iff.mp ht
      change L.derivative (f+g) x = L.derivative f x + L.derivative g x
      rw [derivative,derivative,derivative,fderiv_add hf hg,Pi.add_apply,map_add]
      abel
    · intro s g x hs hg _
      let f : X → ListSpace r := s
      have hf : DifferentiableAt ℝ f x := differentiable_iff.mp hs
      have hd := mvfderiv_smul hg hf.mdifferentiableAt
      apply ContinuousLinearMap.ext
      intro v
      have he := DFunLike.congr_fun hd v
      simp only [mvfderiv,mfderiv_eq_fderiv] at he ⊢
      change fderiv ℝ (g • f) x v - L.coefficients r x (g x • f x) v =
        g x • (fderiv ℝ f x v - L.coefficients r x (f x) v) + fderiv ℝ g x v • f x
      rw [map_smul,smul_apply,smul_sub]
      change fderiv ℝ (g • f) x v = g x • fderiv ℝ f x v + fderiv ℝ g x v • f x at he
      rw [he]
      abel

theorem connection_compatible (r : ℕ) : (L.connection r).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x Y s t _ hs ht
  let f : X → ListSpace r := s
  let g : X → ListSpace r := t
  change mvfderiv I (fun y => inner ℝ (f y) (g y)) x (Y x) =
    inner ℝ (L.derivative f x (Y x)) (g x) + inner ℝ (f x) (L.derivative g x (Y x))
  rw [mvfderiv,mfderiv_eq_fderiv,derivative_apply,derivative_apply,inner_sub_left,inner_sub_right]
  change fderiv ℝ (fun y => inner ℝ (f y) (g y)) x (Y x : X) = _
  rw [fderiv_inner_apply ℝ (f := f) (g := g) (differentiable_iff.mp hs) (differentiable_iff.mp ht)]
  have he := Slot.action_skew _ (L.omega_skew x (Y x)) (f x) (g x)
  unfold correction
  rw [he]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem connection_smooth (r : ℕ) : Current.SmoothConnection (L.connection r) := by
  intro U ho
  constructor
  intro s hs
  have hd : ContDiffOn ℝ ∞ (show X → ListSpace r from s) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    rw [← regular_iff]
    simpa using hs.contMDiffAt (ho.mem_nhds hx)
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_section]
  have h := (L.derivative_smooth ho hd).contDiffAt (ho.mem_nhds hx)
  apply h.contMDiffAt.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  ext1 v
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,Fibres,
    Trivial.fiberBundle_trivializationAt',connection]
  rfl

def bundle (r : ℕ) : Heat.Plane.BundleData where
  A := ListSpace r
  V := Fibres r
  D := L.connection r
  regular := L.connection_smooth r
  compatible := L.connection_compatible r

end Leaf
end Curvature.Sharp.Frame
