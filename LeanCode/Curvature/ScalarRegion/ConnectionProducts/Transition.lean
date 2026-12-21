import Curvature.Cartan.Slab

/-!
# Derivatives of the two frame changes

Lemma 124.8 (`st:fm187-1:connection-products`). In an ambient chart
the frame columns and the signed metric rows give smooth extensions
of the two transition matrices. Their first derivatives contain the
Christoffel action and the frame connection with opposite signs.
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

structure FrameRep (C : Setting I g t) (a p : M) where
  Z : Slot → E → E
  U : Slot → Set E
  rep : ∀ i, VectorRepresentative I (C.e i) a p (Z i) (U i)

theorem frame_rep (C : Setting I g t) (hp : p ∈ (extChartAt I a).source) :
    Nonempty (FrameRep C a p) := by
  choose Z U h using fun i => C.smooth i p a hp
  exact ⟨⟨Z,U,h⟩⟩

namespace FrameRep

variable {C : Setting I g t} (F : FrameRep C a p) (b : Basis Slot ℝ E)
    {G : E → Chart.Form E} {U : Set E} (hG : MetricRepresentative I g a p G U)

def forward (G : E → Chart.Form E) (x : E) : Mat :=
  Matrix.of fun i j => sign i * G x (F.Z i x) (b j)

def inverse (x : E) : Mat :=
  Matrix.of fun i j => b.dualBasis i (F.Z j x)

def domain (U : Set E) := U ∩ ⋂ i, F.U i

theorem sub (i : Slot) : F.domain U ⊆ F.U i :=
  fun _ h => mem_iInter.mp h.2 i

include hG in
theorem open_domain : IsOpen (F.domain U) :=
  hG.metric.isOpen.inter (isOpen_iInter_of_finite fun i => (F.rep i).isOpen)

include hG in
theorem mem_domain : extChartAt I a p ∈ F.domain U :=
  ⟨hG.mem,mem_iInter.mpr fun i => (F.rep i).mem⟩

theorem inverse_eq {q : M} (hq : q ∈ (preferred C.atlas a).chart.source)
    (hu : extChartAt I a q ∈ F.domain U) :
    F.inverse b (extChartAt I a q) =
      transition (C.frame q) ((preferred C.atlas a).basis C.atlas hq b) := by
  have hx : q ∈ (extChartAt I a).source := by rw [extChartAt_source]; exact hq
  ext i j
  rw [inverse,Matrix.of_apply,(F.rep j).eval hx (F.sub j hu),
    transition_apply,SmoothChart.dual_apply]
  rfl

include hG in
theorem forward_eq {q : M} (hq : q ∈ (preferred C.atlas a).chart.source)
    (hu : extChartAt I a q ∈ F.domain U) :
    F.forward b G (extChartAt I a q) =
      transition ((preferred C.atlas a).basis C.atlas hq b) (C.frame q) := by
  have hx : q ∈ (extChartAt I a).source := by rw [extChartAt_source]; exact hq
  let A := preferred C.atlas a
  let P : MetricRepresentative I g a q G U := ⟨hx,hu.1,hG.metric,hG.agrees⟩
  ext i j
  rw [forward,Matrix.of_apply,(F.rep i).eval hx (F.sub i hu),transition_apply,
    Basis.dualBasis_apply,C.coord,C.metric.symm q]
  have h : chartD I a q (A.basis C.atlas hq b j) = b j := A.D_basis C.atlas hq b _
  rw [← h]
  exact congrArg (sign i * ·) (P.eval hx hu.1 _ _)

local notation "x₀" => extChartAt I a p
variable (u : TangentSpace I p)

include hG in
theorem column (j : Slot) :
    fderiv ℝ (F.Z j) x₀ (chartD I a p u) +
        christoffel G x₀ (chartD I a p u) (F.Z j x₀) =
      ∑ i, C.Aform p u i j • F.Z i x₀ := by
  have h := Cartan.vector_eval C.atlas C.metric.toSmoothMetric
    (O := univ) (Y := C.e j) (fun q _ => C.smooth j q) (mem_univ p) hG (F.rep j) u
  rw [← h,C.derivative_frame,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,(F.rep i).eval hG.source (F.rep i).mem]

variable {c : ℝ → E} (hc : HasDerivAt c (chartD I a p u) 0) (he : c 0 = extChartAt I a p)

include hc he in
theorem Z_jet (j : Slot) : HasDerivAt (F.Z j ∘ c)
    (fderiv ℝ (F.Z j) x₀ (chartD I a p u)) 0 := by
  have hj : DifferentiableAt ℝ (F.Z j) (c 0) := by
    rw [he]
    exact ((F.rep j).smooth.contDiffAt
      ((F.rep j).isOpen.mem_nhds (F.rep j).mem)).differentiableAt (by simp)
  have h := hj.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at h
  exact h

include hG hc he in
theorem inverse_jet :
    let N := F.inverse b x₀
    let Γ := frameMatrix b (christoffel G x₀ (chartD I a p u))
    MatrixJet (F.inverse b ∘ c) N (N * C.Aform p u - Γ * N) := by
  intro N Γ
  refine ⟨by rw [Function.comp_apply,he],fun i j => ?_⟩
  have h := (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (F.Z_jet u hc he j)
  have h₁ : (N * C.Aform p u) i j =
      b.dualBasis i (∑ k, C.Aform p u k j • F.Z k x₀) := by
    simp only [N,inverse,Matrix.mul_apply,Matrix.of_apply,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h₂ : (Γ * N) i j =
      b.dualBasis i (christoffel G x₀ (chartD I a p u) (F.Z j x₀)) := by
    simp only [Matrix.mul_apply,Γ,frameMatrix_apply,N,inverse,Matrix.of_apply]
    exact evaluation_sum b ((b.dualBasis i).comp (christoffel G x₀ (chartD I a p u)).toLinearMap) (F.Z j x₀)
  rw [Matrix.sub_apply,h₁,h₂,← F.column hG u j,map_add,add_sub_cancel_right]
  exact h

private theorem flip_entry (i j : Slot) :
    sign i * C.Aform p u j i = -(C.Aform p u i j * sign j) := by
  have h : sign j * C.Aform p u j i = -(sign i * C.Aform p u i j) := C.skew p u j i
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢ <;> linarith

set_option maxHeartbeats 420000 in
include hG hc he in
theorem forward_jet :
    let L := F.forward b G x₀
    let Γ := frameMatrix b (christoffel G x₀ (chartD I a p u))
    MatrixJet (F.forward b G ∘ c) L (L * Γ - C.Aform p u * L) := by
  intro L Γ
  refine ⟨by rw [Function.comp_apply,he],fun i j => ?_⟩
  let v := chartD I a p u
  have h₀ : DifferentiableAt ℝ G (c 0) := by
    rw [he]
    exact (hG.metric.smooth.contDiffAt (hG.metric.isOpen.mem_nhds hG.mem)).differentiableAt
      (by simp)
  have hh := h₀.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at hh
  have H := (((hh.clm_apply (F.Z_jet u hc he i)).clm_apply
    (hasDerivAt_const (0:ℝ) (b j))).const_mul (sign i))
  have h₁ : (L * Γ) i j = sign i * G x₀ (F.Z i x₀) (christoffel G x₀ v (b j)) := by
    simp only [Matrix.mul_apply,L,Γ,frameMatrix_apply,forward,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
    exact congrArg (sign i * ·) (evaluation_sum b (G x₀ (F.Z i x₀)).toLinearMap (christoffel G x₀ v (b j)))
  have h₂ : -(C.Aform p u * L) i j =
      sign i * G x₀ (∑ k, C.Aform p u k i • F.Z k x₀) (b j) := by
    simp only [Matrix.mul_apply,L,forward,Matrix.of_apply,map_sum,sum_apply,
      map_smul,smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc,← mul_assoc,flip_entry u i k,neg_mul]
  have h₃ : (L * Γ - C.Aform p u * L) i j =
      sign i * (fderiv ℝ G x₀ v (F.Z i x₀) (b j) +
        G x₀ (fderiv ℝ (F.Z i) x₀ v) (b j)) := by
    rw [Matrix.sub_apply,sub_eq_add_neg,h₁,h₂,← F.column hG u i,map_add (G x₀),add_apply,
      hG.metric.compatible hG.mem]
    dsimp only [v]
    ring
  rw [h₃]
  simpa only [Function.comp_apply,he,add_apply,map_zero,add_zero] using! H

end FrameRep
end Curvature.ScalarRegion.ConnectionProducts
