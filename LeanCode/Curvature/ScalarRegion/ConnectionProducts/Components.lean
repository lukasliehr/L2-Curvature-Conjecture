import Curvature.ScalarRegion.ConnectionProducts.Transition

/-!
# Mixed component arrays in a moving frame

Lemma 124.8 (`st:fm187-1:connection-products`). Local smooth
extensions of the two transition matrices transform the complete
array of the tensor. The matrix jet calculation differentiates every
slot before restricting back to the original side.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap
open Connection (Setting Mat sign)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {a p : M}
    {C : Setting I g t} {b : Basis Slot ℝ E}
    {r s : ℕ} {Z : Ambient I M r s}

def array (C : Setting I g t) (Z : Ambient I M r s) (p : M) := componentArray (C.frame p) (Z p)

def directions (C : Setting I g t) (Z : Ambient I M r s) (p : M) (X : TangentSpace I p) :
    Entries Slot r s := Matrix.of fun i j => mvfderiv I (fun q => array C Z q i j) p X

namespace FrameRep

variable (F : FrameRep C a p) (R : Rep (preferred C.atlas a) g b Z p)

def transformed (x : E) := Tensor.act (F.forward b R.metric x) (F.inverse b x) (R.tensor x)

theorem metric : MetricRepresentative I g a p R.metric R.domain :=
  ⟨by rw [extChartAt_source]; exact R.source,R.mem,R.regular,R.metric_agrees⟩

theorem smooth_transformed : Cap.SmoothArray (F.transformed R) (F.domain R.domain) := by
  intro i j
  have hc (i) := (F.rep i).smooth.mono (F.sub (U := R.domain) i)
  have hg := R.regular.smooth.mono (show F.domain R.domain ⊆ R.domain from inter_subset_left)
  simp only [transformed,Tensor.act_apply,forward,inverse,Matrix.of_apply]
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ContDiffOn.mul (ContDiffOn.mul ?_ ?_) ((R.smooth k l).mono inter_subset_left)
  · exact contDiffOn_prod fun u _ =>
      contDiffOn_const.mul ((hg.clm_apply (hc _)).clm_apply contDiffOn_const)
  · exact contDiffOn_prod fun v _ =>
      (b.dualBasis _).toContinuousLinearMap.contDiff.comp_contDiffOn (hc _)

theorem agrees {q} (hq : q ∈ (extChartAt I a).source)
    (hu : extChartAt I a q ∈ F.domain R.domain) :
    F.transformed R (extChartAt I a q) = array C Z q := by
  let A := preferred C.atlas a
  have hx : q ∈ A.chart.source := by rwa [extChartAt_source] at hq
  have h : R.tensor (extChartAt I a q) = componentArray (A.basis C.atlas hx b) (Z q) := by
    ext i j
    rw [R.agrees ⟨(extChartAt I a).map_source hq,hu.1⟩]
    exact entries_apply b _ A C.atlas hx i j
  rw [transformed,F.forward_eq b (metric (C := C) R) hx hu,F.inverse_eq b hx hu,h,array,
    componentArray_transition (A.basis C.atlas hx b) (C.frame q)]
  rfl

theorem scalar (i : Fin r → Slot) (j : Fin s → Slot) :
    ScalarRepresentative I (fun q => array C Z q i j) a p
      (fun x => F.transformed R x i j) (F.domain R.domain) :=
  ⟨F.open_domain (metric (C := C) R),F.mem_domain (metric (C := C) R),F.smooth_transformed R i j,
    fun _ hq hu => congrArg (fun A => A i j) (F.agrees R hq hu)⟩

include F R in
theorem array_derivative (u : TangentSpace I p) :
    covar (C.Aform p u) (array C Z p) (directions C Z p u) =
      componentArray (C.frame p) (Tensor.insert 0 u (localDerivative C.atlas g b Z p)) := by
  let A := preferred C.atlas a
  let e := A.basis C.atlas R.source b
  let x := extChartAt I a p
  let v := chartD I a p u
  let c (t : ℝ) := x + t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have he : c 0 = x := by simp [c]
  have hp := (metric (C := C) R).source
  have h₀ := F.mem_domain (metric (C := C) R)
  have hM := F.forward_jet b (metric (C := C) R) u hc he
  have hN := F.inverse_jet b (metric (C := C) R) u hc he
  have hX := curve_jet R.smooth (R.regular.isOpen.mem_nhds R.mem) hc he
  have hY := curve_jet (F.smooth_transformed R)
    ((F.open_domain (metric (C := C) R)).mem_nhds h₀) hc he
  have ht := covar_transition hM hN hX hY (.refl _ _)
  have hD : partials (F.transformed R) x v = directions C Z p u := by
    ext i j
    exact (DFunLike.congr_fun ((F.scalar R i j).deriv hp h₀) u).symm
  have hJ : componentArray e (Tensor.insert 0 u (localDerivative C.atlas g b Z p)) =
      corrected b R.metric R.tensor x v := by
    rw [R.localDerivative_eq C.atlas]
    exact Matrix.ext fun i j => R.insert_value C.atlas u i j
  rw [componentArray_transition e (C.frame p),hJ]
  erw [
    hD,F.agrees R hp h₀,F.forward_eq b (metric (C := C) R) R.source h₀,F.inverse_eq b R.source h₀] at ht
  exact ht

end FrameRep

end Curvature.ScalarRegion.ConnectionProducts
