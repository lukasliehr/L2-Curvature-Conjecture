import Curvature.Atoms.WeakRegular.Scalar.Line
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

/-!
# The scalar connection on the initial section

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). The
connection is the full differential on the smooth cut. Real metric
compatibility and commutation with multiplication by complex constants
give the Hermitian connection required in Lemma 36.1.
-/

open Filter MeasureTheory Bundle Manifold Set
open scoped Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.Scalar
open Heat Hermitian

attribute [local instance] InnerProductSpace.complexToReal

local notation "E" => Bel.Boundary.Plane
local notation "I" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]

def connection : CovariantDerivative I ℂ (Line M) where
  toFun s := mvfderiv I (show M → ℂ from s)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      exact mvfderiv_add (differentiable_iff.mp hs) (differentiable_iff.mp ht)
    · intro s g x hs hg _
      exact mvfderiv_smul hg (differentiable_iff.mp hs)

omit [IsManifold I ∞ M] in
theorem connection_apply (f : M → ℂ) (x : M) (v : TangentSpace I x) :
    connection M f x v = mvfderiv I f x v := rfl

set_option backward.isDefEq.respectTransparency false in
theorem smooth : Current.SmoothConnection (connection M) := by
  intro U ho
  constructor
  intro s hs x hx
  have hd : ContMDiffAt I C ∞ (show M → ℂ from s) x :=
    smooth_iff.mp (hs.contMDiffAt (ho.mem_nhds hx))
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_section]
  apply (hd.mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  ext v
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, Line,
    Trivial.fiberBundle_trivializationAt', inTangentCoordinates,connection_apply,mvfderiv]
  rfl

omit [IsManifold I ∞ M] in
theorem complex : ComplexConnection (connection M) := by
  intro c s hs x v
  let f : M → ℂ := s
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hf : MDifferentiableAt I C f x := (smooth_iff.mp (hs x)).mdifferentiableAt (by simp)
  have he := mfderiv_comp x (L.differentiableAt.mdifferentiableAt (x := f x)) hf
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  exact DFunLike.congr_fun he v

set_option backward.isDefEq.respectTransparency false in
theorem compatible : (connection M).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x Y s t _ hs ht
  let f : M → ℂ := s
  let g : M → ℂ := t
  have hf : MDifferentiableAt I C f x := differentiable_iff.mp hs
  have hg : MDifferentiableAt I C g x := differentiable_iff.mp ht
  let B : ℂ × ℂ → ℝ := fun z => inner ℝ z.1 z.2
  have hb : DifferentiableAt ℝ B (f x,g x) := differentiable_inner (𝕜 := ℝ) (f x,g x)
  have he := mfderiv_comp (f := fun z => (f z,g z)) x hb.mdifferentiableAt (hf.prodMk_space hg)
  have he' : mfderiv I 𝓘(ℝ,ℂ × ℂ) (fun z => (f z,g z)) x =
      (mfderiv I C f x).prod (mfderiv I C g x) := by
    have H : HasMFDerivAt I 𝓘(ℝ,ℂ × ℂ) (fun z => (f z,g z)) x
        ((mfderiv I C f x).prod (mfderiv I C g x)) :=
      ⟨hf.continuousAt.prodMk hg.continuousAt,hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
    exact H.mfderiv
  rw [mfderiv_eq_fderiv,he'] at he
  change mfderiv I 𝓘(ℝ,ℝ) (B ∘ fun p => (f p,g p)) x (Y x) =
    inner ℝ (mvfderiv I f x (Y x)) (g x) + inner ℝ (f x) (mvfderiv I g x (Y x))
  rw [he,add_comm]
  have hh := fderiv_inner_apply ℝ (f := Prod.fst) (g := Prod.snd) (x := (f x,g x))
    differentiableAt_fst differentiableAt_snd ((mvfderiv I f x (Y x)),(mvfderiv I g x (Y x)))
  rw [fderiv_fst,fderiv_snd] at hh
  exact hh

end Curvature.Atoms.Scalar
