import Curvature.Sequence.ControlledCover.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Covariant differentiation of a C¹ expansion

For `st:higher-transfer:cover`, both the derivative of the coefficients
and the covariant derivatives of the frame occur in the pointwise
formula. Two expansions of the same germ give the same map, including
in rank zero.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence
open Harmonic (X)

local notation "I" => 𝓘(ℝ, X)
local notation "T" => TangentSpace I
local notation "R" => 𝓘(ℝ, ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x} {U : Set M} {p : M}

namespace COne

variable {ι : Type*}

omit [IsManifold I ∞ M] in
theorem finite_sum (D : CovariantDerivative I B V) {s : ι → ∀ x, V x}
    (hs : ∀ i, MDifferentiableAt I ((I).prod 𝓘(ℝ,B)) (T% (s i)) p) (J : Finset ι) :
    MDifferentiableAt I ((I).prod 𝓘(ℝ,B)) (T% (∑ i ∈ J, s i)) p ∧
    D (∑ i ∈ J, s i) p = ∑ i ∈ J, D (s i) p := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,D.zero]
    exact ⟨(contMDiff_zeroSection ℝ V (n := 1)).mdifferentiable one_ne_zero p,rfl⟩
  | insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      D.isCovariantDerivativeOnUniv.add (hs i) ih.1,ih.2]
    exact ⟨mdifferentiableAt_add_section (hs i) ih.1,rfl⟩

variable [Fintype ι]

omit [IsManifold I ∞ M] in
theorem expansion (D : CovariantDerivative I B V)
    {s : ι → ∀ x, V x} {f : ι → M → ℝ}
    (hZ : ContMDiffAt I ((I).prod 𝓘(ℝ,B)) 1 (T% Z) p)
    (hs : ∀ i, ContMDiffAt I ((I).prod 𝓘(ℝ,B)) ∞ (T% (s i)) p)
    (hf : ∀ i, ContMDiffAt I R 1 (f i) p)
    (he : ∀ᶠ q in 𝓝 p, Z q = ∑ i, f i q • s i q) :
    D Z p = ∑ i, (f i p • D (s i) p + (mvfderiv I (f i) p).smulRight (s i p)) := by
  have hs' i := (hs i).mdifferentiableAt (by simp)
  have hf' i := (hf i).mdifferentiableAt one_ne_zero
  have h := finite_sum D (s := fun i => f i • s i)
    (fun i => (hf' i).smul_section (hs' i)) Finset.univ
  have he' : ∀ᶠ q in 𝓝 p, Z q = (∑ i, f i • s i) q := by
    filter_upwards [he] with q hq
    rw [Finset.sum_apply]
    exact hq
  rw [D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hZ.mdifferentiableAt one_ne_zero) h.1 univ_mem he',h.2]
  exact Finset.sum_congr rfl fun i _ =>
    D.isCovariantDerivativeOnUniv.leibniz (hs' i) (hf' i)

variable [ContMDiffVectorBundle ∞ B V I] [FiniteDimensional ℝ B]

omit [IsManifold I ∞ M] in
theorem local_formula (D : CovariantDerivative I B V)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z))
    (e : Trivialization B (TotalSpace.proj : TotalSpace B V → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ B) (hp : p ∈ e.baseSet) :
    let f := fun i => LinearMap.piApply (e.localFrame_coeff I b i) Z
    let s := e.localFrame b
    D Z p = ∑ i, (f i p • D (s i) p + (mvfderiv I (f i) p).smulRight (s i p)) :=
  expansion D (hZ p)
    (fun i => ((e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffOn i).contMDiffAt
      (e.open_baseSet.mem_nhds hp))
    (contMDiffAt_localFrame_coeff b hp (hZ p)) (e.eventually_eq_localFrame_sum_coeff_smul b hp)

theorem scalar_continuous {f : M → ℝ} {Y : ∀ q : M, T q}
    (ho : IsOpen U) (hf : ContMDiffOn I R 1 f U)
    (hY : ContinuousOn (fun q => TotalSpace.mk' X q (Y q)) U) :
    ContinuousOn (fun x => mvfderiv I f x (Y x)) U := by
  have hh := hf.continuousOn_tangentMapWithin le_rfl ho.uniqueMDiffOn
  have hc := (tangentBundleModelSpaceHomeomorph R).continuous.comp_continuousOn
    (hh.comp hY (fun _ hx => hx))
  refine hc.snd.congr fun x hx => ?_
  change mvfderiv I f x (Y x) = mfderivWithin I R f U x (Y x)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hx)]
  rfl

end COne
end Curvature.Sequence
