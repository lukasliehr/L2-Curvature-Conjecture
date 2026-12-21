import Curvature.Sequence.ControlledCover.Formula
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The derivative formula in any smooth frame

For a smooth local frame the coefficients of a C¹ section are C¹.
Solve the pointwise Gram system, whose inverse is smooth on the
given open frame domain. Every transition therefore computes the
same underlying covariant derivative.

See `st:higher-transfer:cover`.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold Module
open scoped ContDiff Topology Manifold RealInnerProductSpace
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
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] {s : ι → ∀ x, V x}

omit [IsManifold I ∞ M] in
private theorem matrix_entry_inverse [DecidableEq ι] {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, ContMDiffAt I R 1 (fun x => A x i j) p) (hdet : (A p).det ≠ 0)
    (i j : ι) : ContMDiffAt I R 1 (fun x => (A x)⁻¹ i j) p := by
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  let a := fun x i j => A x i j
  have ha : ContMDiffAt I 𝓘(ℝ,ι → ι → ℝ) 1 a p :=
    contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mpr (hA i)
  have hi := (A p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hc : ContDiffAt ℝ 1 (fun m : Matrix ι ι ℝ => m⁻¹) (A p) := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact contDiffAt_ringInverse ℝ hi.unit
  have hh : ContDiffAt ℝ 1 (fun t => (L t)⁻¹) (a p) :=
    ContDiffAt.comp (a p) (f := L) hc L.contDiff.contDiffAt
  have h : ContDiffAt ℝ 1 (fun t => (L t)⁻¹ i j) (a p) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp (a p) hh
  exact h.comp_contMDiffAt ha

variable [IsContMDiffRiemannianBundle I ∞ B V]

omit [IsManifold I ∞ M] in
theorem frame_coeff (hs : IsLocalFrameOn I B ∞ s U) (ho : IsOpen U) (hp : p ∈ U)
    (hZ : ContMDiffAt I ((I).prod 𝓘(ℝ,B)) 1 (T% Z) p) (i : ι) :
    ContMDiffAt I R 1 (fun x => hs.coeff i x (Z x)) p := by
  classical
  let G := fun x => Matrix.gram ℝ (fun i => s i x)
  let c := fun x j => ⟪s j x,Z x⟫
  have hd (x) (hx : x ∈ U) : (G x).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hs.linearIndependent hx)
  have hr (j) := (hs.contMDiffAt ho hp j).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hG (j k) : ContMDiffAt I R 1 (fun x => G x j k) p :=
    ContMDiffAt.inner_bundle (b := id) (v := s j) (w := s k) (hr j) (hr k)
  have hc (j) : ContMDiffAt I R 1 (fun x => c x j) p :=
    ContMDiffAt.inner_bundle (b := id) (v := s j) (w := Z) (hr j) hZ
  have h : ContMDiffAt I R 1 (fun x => ((G x)⁻¹).mulVec (c x) i) p :=
    ContMDiffAt.sum (t := Finset.univ) (f := fun j x => (G x)⁻¹ i j * c x j)
      (fun j _ => (matrix_entry_inverse hG (hd p hp) i j).mul (hc j))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [ho.eventually_mem hp] with x hx
  let f := fun j => hs.coeff j x (Z x)
  have he : c x = (G x).mulVec f := by
    funext j
    have hh := congrArg (fun z => ⟪s j x,z⟫) (hs.coeff_sum_eq Z hx)
    simp only [inner_sum,real_inner_smul_right] at hh
    exact hh.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),
    Matrix.one_mulVec]

omit [IsManifold I ∞ M] in
theorem frame_formula (D : CovariantDerivative I B V) (hs : IsLocalFrameOn I B ∞ s U)
    (ho : IsOpen U) (hp : p ∈ U)
    (hZ : ContMDiffAt I ((I).prod 𝓘(ℝ,B)) 1 (T% Z) p) :
    D Z p = ∑ i, (hs.coeff i p (Z p) • D (s i) p +
      (mvfderiv I (fun q => hs.coeff i q (Z q)) p).smulRight (s i p)) :=
  expansion D hZ (hs.contMDiffAt ho hp) (frame_coeff hs ho hp hZ)
    (hs.eventually_eq_sum_coeff_smul Z (ho.mem_nhds hp))

end COne
end Curvature.Sequence
