import Curvature.SpatialCap.Setting.Face
import Curvature.SpatialCap.Setting.Frame

/-!
# Independence of the screen and measurability on each null level

Definition 128.1 (`st:spatial-cap:setting`), (C6). A pair of
orthonormal vectors tangent to a spatial section is completed with
the spatial normal. The resulting orthogonal matrix transfers the
square sum to the projected reference frame. This gives a continuous
formula on the face without choosing local screen fields.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ortho_sum (U : Matrix (Fin 3) (Fin 3) ℝ) (hu : U * Uᵀ = 1)
    (w : Fin 3 → E) :
    ∑ i, ‖∑ j, U i j • w j‖^2 = ∑ j, ‖w j‖^2 := by
  have hh (j k) : ∑ i, U i j * U i k = if j = k then 1 else 0 := by
    have H : Uᵀ * U = 1 := mul_eq_one_comm.mp hu
    rw [← Matrix.one_apply,← H,Matrix.mul_apply]
    rfl
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hh,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

namespace Face

variable {p : Parameters} {C : Cylinder p} (H : Face C) {z : ChartPoint}

/-- Orthogonality to T and N is tangency to the section by
`Face.tangent_iff`. -/
structure Screen (H : Face C) (z : ChartPoint) (ε : Fin 2 → ChartPoint) : Prop where
  spatial : ∀ i, (ε i).1 = 0
  tangent : ∀ i, C.g z (H.N z) (ε i) = 0
  orthonormal : ∀ i j, C.g z (ε i) (ε j) = if i = j then 1 else 0

def project (z : ChartPoint) : ChartPoint →L[ℝ] ChartPoint :=
  ContinuousLinearMap.id ℝ ChartPoint - (C.g z (H.N z)).smulRight (H.N z)

theorem project_apply (z w : ChartPoint) :
    H.project z w = w - C.g z (H.N z) w • H.N z := rfl

theorem project_normal (hz : z ∈ H.inside) : H.project z (H.N z) = 0 := by
  rw [H.project_apply,H.unit hz,one_smul,sub_self]

theorem project_screen {ε : Fin 2 → ChartPoint} (h : H.Screen z ε) (j : Fin 2) :
    H.project z (ε j) = ε j := by
  rw [H.project_apply,h.tangent,zero_smul,sub_zero]

theorem screen_sum (hz : z ∈ H.inside) {ε : Fin 2 → ChartPoint} (h : H.Screen z ε)
    (L : ChartPoint →L[ℝ] E) :
    ∑ j, ‖L (ε j)‖^2 = ∑ i : Fin 3, ‖L (H.project z (C.e i.succ z))‖^2 := by
  let b : Fin 3 → ChartPoint := Fin.cons (H.N z) ε
  have hs (i) : (b i).1 = 0 := by
    cases i using Fin.cases with
    | zero => exact H.spatial hz
    | succ i => exact h.spatial i
  have hg (i j) : C.g z (b i) (b j) = if i = j then 1 else 0 := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa [b] using H.unit hz
    · simp [b,h.tangent,Ne.symm (Fin.succ_ne_zero _)]
    · rw [C.symm hz.1.1]
      simp [b,h.tangent]
    · simp [b,h.orthonormal]
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => C.g z (b i) (C.e j.succ z)
  have hu : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact (C.spatial_pair hz.2 (hs i) (b j)).trans (hg i j)
  let F := L.comp (H.project z)
  have he (i) : ∑ j : Fin 3, U i j • F (C.e j.succ z) = F (b i) := by
    simpa only [U,Matrix.of_apply,map_sum,map_smul] using congrArg F (C.expand hz.2 (hs i))
  have hh := ortho_sum U hu (fun j => F (C.e j.succ z))
  simp_rw [he] at hh
  rw [Fin.sum_univ_succ] at hh
  simpa only [F,b,Fin.cons_zero,Fin.cons_succ,ContinuousLinearMap.comp_apply,
    H.project_normal hz,H.project_screen h,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_add] using hh

def length (f : ChartPoint → E) (z : ChartPoint) :=
  let D := fderivWithin ℝ f p.K z
  √(‖D (H.L z)‖^2 + ∑ i : Fin 3, ‖D (H.project z (C.e i.succ z))‖^2)

theorem length_sq (hz : z ∈ H.inside) {ε : Fin 2 → ChartPoint} (h : H.Screen z ε)
    (f : ChartPoint → E) :
    H.length f z ^ 2 = ‖fderivWithin ℝ f p.K z (H.L z)‖^2 +
      ∑ j, ‖fderivWithin ℝ f p.K z (ε j)‖^2 := by
  rw [H.screen_sum hz h]
  exact Real.sq_sqrt (by positivity)

theorem continuous_length {f : ChartPoint → E} (hf : ContDiffOn ℝ 1 f p.K) :
    ContinuousOn (H.length f) H.inside := by
  have hL : ContinuousOn H.L H.inside := H.regular.smoothOn.continuousOn.mono inter_subset_left
  have he (i) : ContinuousOn (C.e i) H.inside :=
    (C.smooth i).smoothOn.continuousOn.mono inter_subset_right
  have hN : ContinuousOn H.N H.inside := hL.sub (he 0)
  have hg : ContinuousOn C.g H.inside := C.smoothg.smoothOn.continuousOn.mono fun _ hz => hz.1.1
  have hD := (hf.continuousOn_fderivWithin p.unique le_rfl).mono
    (show H.inside ⊆ p.K from inter_subset_right)
  apply ContinuousOn.sqrt
  refine ((hD.clm_apply hL).norm.pow 2).add (continuousOn_finsetSum _ fun i _ => ?_)
  exact (hD.clm_apply ((he i.succ).sub
    (((hg.clm_apply hN).clm_apply (he i.succ)).smul hN))).norm.pow 2

theorem borel_length {f : ChartPoint → E} (hf : ContDiffOn ℝ 1 f p.K) :
    Measurable (H.inside.restrict (H.length f)) :=
  (continuousOn_iff_continuous_restrict.mp (H.continuous_length hf)).measurable

end Face
end Curvature.SpatialCap
