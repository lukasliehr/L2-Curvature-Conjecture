import Curvature.Initial.TensorLeaf.Frame
import Curvature.Heat.Setting
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The tensor connection in the chosen frame

The list bundle carries the induced smooth real metric connection.
Each slot is covariant and contributes the same signed action of
the Levi-Civita connection matrix of the orthonormal frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.TensorLeaf
open Heat.Plane (X Comparable)
open Sharp.Frame (ListSpace Word)
open Sharp.Frame.Leaf (Fibres differentiable_iff regular_iff)
open Bundle Manifold
open scoped Bundle Manifold

variable {K : ℝ} (P : Comparable K)
variable {r : ℕ}

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

def matrix (x : X) (v : ListSpace r) : X →L[ℝ] ListSpace r :=
  LinearMap.toContinuousLinearMap {
    toFun w := correction P x w v
    map_add' a b := by
      apply PiLp.ext
      intro i
      have hh (j k) : omega P x (a+b) j k = omega P x a j k + omega P x b j k := by
        change (P.g x).flip (e P x j) (linearGradient P x k (a+b)) = _
        rw [map_add,map_add]
        rfl
      simp only [correction,Sharp.Frame.Slot.action_apply,hh,add_mul,Finset.sum_add_distrib,PiLp.add_apply]
    map_smul' t a := by
      apply PiLp.ext
      intro i
      have hh (j k) : omega P x (t • a) j k = t * omega P x a j k := by
        change (P.g x).flip (e P x j) (linearGradient P x k (t • a)) = _
        rw [map_smul,map_smul]
        rfl
      simp only [correction,Sharp.Frame.Slot.action_apply,hh,mul_assoc,Finset.mul_sum,
        PiLp.smul_apply,RingHom.id_apply,smul_eq_mul] }

def coefficients (r : ℕ) (x : X) : ListSpace r →L[ℝ] X →L[ℝ] ListSpace r :=
  LinearMap.toContinuousLinearMap {
    toFun := matrix P x
    map_add' a b := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change correction P x v (a+b) i = correction P x v a i + correction P x v b i
      simp only [correction,Sharp.Frame.Slot.action_apply,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' t a := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change correction P x v (t • a) i = t * correction P x v a i
      simp only [correction,Sharp.Frame.Slot.action_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,
        mul_left_comm] }

theorem coefficients_apply (x : X) (z : ListSpace r) (v : X) :
    coefficients P r x z v = correction P x v z := rfl

theorem coefficients_smooth (r : ℕ) : ContDiff ℝ ∞ (coefficients P r) := by
  refine contDiff_clm_apply_iff.mpr fun z => contDiff_clm_apply_iff.mpr fun v =>
    (contDiff_piLp 2).mpr fun w => ?_
  simp only [coefficients_apply P,correction,Sharp.Frame.Slot.action_apply]
  exact ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    (omega_smooth P v _ _).mul contDiff_const

def derivative (f : X → ListSpace r) (x : X) : X →L[ℝ] ListSpace r :=
  fderiv ℝ f x - coefficients P r x (f x)

theorem derivative_apply (f : X → ListSpace r) (x v : X) :
    derivative P f x v = fderiv ℝ f x v - correction P x v (f x) := rfl

theorem derivative_smooth {f : X → ListSpace r} {U : Set X} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (derivative P f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).sub
    ((coefficients_smooth P r).contDiffOn.clm_apply hf)

local notation "I" => 𝓘(ℝ,X)

def connection (r : ℕ) : CovariantDerivative I (ListSpace r) (Fibres r) where
  toFun s := derivative P s
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      let f : X → ListSpace r := s
      let g : X → ListSpace r := t
      have hf : DifferentiableAt ℝ f x := differentiable_iff.mp hs
      have hg : DifferentiableAt ℝ g x := differentiable_iff.mp ht
      change derivative P (f+g) x = derivative P f x + derivative P g x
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
      change fderiv ℝ (g • f) x v - coefficients P r x (g x • f x) v =
        g x • (fderiv ℝ f x v - coefficients P r x (f x) v) + fderiv ℝ g x v • f x
      rw [map_smul,smul_apply,smul_sub]
      change fderiv ℝ (g • f) x v = g x • fderiv ℝ f x v + fderiv ℝ g x v • f x at he
      rw [he]
      abel

theorem connection_compatible (r : ℕ) : (connection P r).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x Y s t _ hs ht
  let f : X → ListSpace r := s
  let g : X → ListSpace r := t
  change mvfderiv I (fun y => inner ℝ (f y) (g y)) x (Y x) =
    inner ℝ (derivative P f x (Y x)) (g x) + inner ℝ (f x) (derivative P g x (Y x))
  rw [mvfderiv,mfderiv_eq_fderiv,derivative_apply,derivative_apply,inner_sub_left,inner_sub_right]
  change fderiv ℝ (fun y => inner ℝ (f y) (g y)) x (Y x : X) = _
  rw [fderiv_inner_apply ℝ (f := f) (g := g) (differentiable_iff.mp hs) (differentiable_iff.mp ht)]
  have he := Sharp.Frame.Slot.action_skew _ (omega_skew P x (Y x)) (f x) (g x)
  unfold correction
  rw [he]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem connection_smooth (r : ℕ) : Current.SmoothConnection (connection P r) := by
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
  have h := (derivative_smooth P ho hd).contDiffAt (ho.mem_nhds hx)
  apply h.contMDiffAt.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  ext1 v
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,Fibres,
    Trivial.fiberBundle_trivializationAt',connection]
  rfl

def bundle (r : ℕ) : Heat.Plane.BundleData where
  A := ListSpace r
  V := Fibres r
  D := connection P r
  regular := connection_smooth P r
  compatible := connection_compatible P r

end Curvature.Initial.TensorLeaf
