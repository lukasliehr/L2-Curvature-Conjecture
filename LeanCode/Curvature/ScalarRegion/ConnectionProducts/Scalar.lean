import Curvature.ScalarRegion.ConnectionProducts.Frame
import Curvature.Connection.Identities
import Curvature.Geometry.Current.Product

/-!
# Scalar Hessians of the frame components

Lemma 124.8 (`st:fm187-1:connection-products`). The component only
needs a local representative in a chart at the given point. Its
differential and the derivative of the inserted frame direction are
the actual ambient ones on the slab.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap
open Connection (Setting Mat sign D)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {p : M}
    (C : Setting I g t) (b : Basis Slot ℝ E)
    {r s : ℕ} {Z : Ambient I M r s} {O : Set M}
    {f : M → ℝ} {τ : E → ℝ} {U : Set E}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem scalar_differentiable (h : ScalarRepresentative I f p p τ U) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) f p := by
  have hc := (h.smooth.contDiffAt (h.isOpen.mem_nhds h.mem)).contMDiffAt
  have hf : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ f p := by
    refine (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) p,
      (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (h.isOpen.mem_nhds h.mem)]
      with q hq hu using (h.agrees q hq hu).symm
  exact hf.mdifferentiableAt (by simp)

theorem scalar_D_differentiable (h : ScalarRepresentative I f p p τ U) (i : Slot) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (D I (C.e i) f) p := by
  obtain ⟨Y,V,hY⟩ := C.smooth i p p (mem_extChartAt_source _)
  have he : ScalarRepresentative I (D I (C.e i) f) p p
      (fun x => fderiv ℝ τ x (Y x)) (U ∩ V) := by
    refine ⟨h.isOpen.inter hY.isOpen,⟨h.mem,hY.mem⟩,
      ((h.smooth.fderiv_of_isOpen h.isOpen (by simp)).mono inter_subset_left).clm_apply
        (hY.smooth.mono inter_subset_right),fun q hq hu => ?_⟩
    rw [D,h.deriv hq hu.1,ContinuousLinearMap.comp_apply,hY.eval hq hu.2]
    rfl
  exact scalar_differentiable he

theorem scalar_hessian (h : ScalarRepresentative I f p p τ U) (a : Slot) :
    Connection.hessian C.metric.toSmoothMetric f p (C.e a p) (C.e a p) =
      D I (C.e a) (D I (C.e a) f) p -
        ∑ k, C.A a p k a * D I (C.e k) f p := by
  let hg := C.metric.toSmoothMetric
  obtain ⟨_,A⟩ := hg.representative_spec p
  let B := Coarea.gradient_representative hg A h
  obtain ⟨_,_,Y⟩ := C.smooth a p p A.source
  have R := ScalarRepresentative.pair A B Y
  have hx := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hy := (Y.smooth.contDiffAt (Y.isOpen.mem_nhds Y.mem)).differentiableAt (by simp)
  let X := gradient I g f
  have he : D I (C.e a) f = fun q => g q (X q) (C.e a q) :=
    funext fun _ => (hg.gradient_pairing f _ _).symm
  have hh : mvfderiv I (D I (C.e a) f) p (C.e a p) =
      g p (hg.vectorDerivative X p (C.e a p)) (C.e a p) +
      g p (X p) (hg.vectorDerivative (C.e a) p (C.e a p)) := by
    rw [he,Setting.e]
    erw [R.deriv A.source R.mem,ContinuousLinearMap.comp_apply,
      A.metric.vector_compatible A.mem _ hx hy,← A.eval A.source A.mem,
      ← A.eval A.source A.mem (X p),SmoothMetric.vectorDerivative,SmoothMetric.vectorDerivative,
      B.vectorDerivativeInChart_apply A.source,Y.vectorDerivativeInChart_apply A.source,
      (chartD_invertible I A.source).self_apply_inverse,
      (chartD_invertible I A.source).self_apply_inverse,B.eval A.source B.mem,Y.eval A.source Y.mem]
  have ht : g p (X p) (hg.vectorDerivative (C.e a) p (C.e a p)) =
      ∑ k, C.A a p k a * D I (C.e k) f p := by
    rw [show X = _ from rfl,hg.gradient_pairing,C.derivative_frame,map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  rw [← ht]
  exact eq_sub_of_add_eq hh.symm

def matrixD {α β : Type*} (I : ModelWithCorners ℝ E H) (X : ∀ q : M, TangentSpace I q)
    (u : M → Matrix α β ℝ) (p : M) : Matrix α β ℝ :=
  Matrix.of fun i j => D I X (fun q => u q i j) p

def dz (a : Slot) (Z : Ambient I M r s) (p : M) :=
  matrixD I (C.e a) (array C Z) p

def scalarBox (Z : Ambient I M r s) (p : M) : Entries Slot r s :=
  Matrix.of fun i j => C.box (fun q => array C Z q i j) p

include b in
theorem scalarBox_eq (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O) :
    scalarBox C Z p = ∑ a, sign a • (matrixD I (C.e a) (dz C a Z) p -
      ∑ k, C.A a p k a • dz C k Z p) := by
  ext i j
  obtain ⟨τ,U,h⟩ := scalar_rep C b hz hp p (mem_extChartAt_source _) i j
  simp only [scalarBox,Matrix.of_apply,Setting.box,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul,scalar_hessian C h]
  rfl

theorem divMatrix_eq (p : M) :
    C.Q p = ∑ a, sign a • (matrixD I (C.e a) (C.A a) p -
      ∑ k, C.A a p k a • C.A k p) := by
  ext i j
  rw [Setting.Q,Matrix.of_apply,C.divOne_eq _ (fun k => C.smooth_A k i j)]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg (sign a * ·) (congrArg (_ - ·) ?_)
  rw [C.derivative_frame,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

end Curvature.ScalarRegion.ConnectionProducts
