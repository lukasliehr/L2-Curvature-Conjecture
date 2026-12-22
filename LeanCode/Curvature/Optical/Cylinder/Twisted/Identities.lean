import Curvature.Optical.Cylinder.Twisted.Rows

/-!
# Exact rows of the projected curl, trace and curvature

For `st:first-optical:twisted` pair the alternating part and the trace
of the projected derivative with a slice vector. All first order terms
combine into one electric source.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base} (C : Connection.Setting I g t)

local notation "D" => domain s
local notation "∇" => A.metric.vectorDerivative

set_option backward.isDefEq.respectTransparency false

theorem spatialFrame_spatial (i : Fin 3) : A.IsSpatial (A.spatialFrame i) :=
  fun _ hz => A.identify_spatial hz _

theorem project_pairing {p : M} (Y : TangentSpace I p) {Z : TangentSpace I p}
    (hZ : g p (A.T p) Z = 0) : g p (A.project p Y) Z = g p Y Z := by
  rw [project,map_add,map_smul,add_apply,smul_apply,hZ,smul_zero,add_zero]

theorem P_pair (hz : z ∈ D) (i j : Fin 3) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) : g (A.Φ z) (A.P z i j) Z =
      -g (A.Φ z) (C.normalSecond (A.Φ z) (A.push z (A.frame z i)) (A.spatialFrame j z)) Z -
        g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z i))) (A.spatialFrame j z) *
          g (A.Φ z) (C.acceleration (A.Φ z)) Z := by
  rw [P,(A.regular_spatialFrame j).endDerivative_eq C (A.spatialFrame_spatial j) hz,map_sub,
    map_neg,map_smul,sub_apply,neg_apply,smul_apply,smul_eq_mul,A.project_pairing _ hZ,
    A.metric.symm _ (A.spatialFrame j z)]

theorem T_deriv (p : M) : ∇ A.T p (A.T p) = C.acceleration p := rfl

include C in
theorem normal_pair_symm (hz : z ∈ D) (i j : Fin 3) :
    g (A.Φ z) (∇ A.T (A.Φ z) (A.spatialFrame i z)) (A.spatialFrame j z) =
      g (A.Φ z) (∇ A.T (A.Φ z) (A.spatialFrame j z)) (A.spatialFrame i z) :=
  C.normal_symm (A.Φ z) (A.spatialFrame_spatial i z hz) (A.spatialFrame_spatial j z hz)

include C in
/-- The spatial difference is one curvature row. -/
theorem curl_screen (hz : z ∈ D) (i j : Fin 2) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) : g (A.Φ z) (A.curl z i.succ j.succ) Z =
      -g (A.Φ z) (A.metric.mixed (A.Φ z) (A.push z (A.frame z i.succ))
        (A.push z (A.frame z j.succ)) (A.T (A.Φ z))) Z := by
  have hc : A.metric.mixed (A.Φ z) (A.spatialFrame i.succ z) (A.spatialFrame j.succ z)
      (A.T (A.Φ z)) = _ :=
    (C.normalSecond_comm (A.Φ z) (A.spatialFrame i.succ z) (A.spatialFrame j.succ z)).symm
  rw [curl,map_sub,sub_apply,A.P_pair C hz _ _ hZ,A.P_pair C hz _ _ hZ,A.push_frame_succ,
    A.push_frame_succ,A.normal_pair_symm C hz i.succ j.succ,hc,map_sub,sub_apply]
  ring

/-- The generator row is the electric curvature row and its source. -/
theorem curl_generator (hz : z ∈ D) (j : Fin 2) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) : g (A.Φ z) (A.curl z 0 j.succ) Z =
      g (A.Φ z) (A.metric.mixed (A.Φ z) (A.push z (A.frame z j.succ))
        (A.push z (A.frame z 0)) (A.T (A.Φ z))) Z +
          C.source (A.Φ z) (A.spatialFrame j.succ z) Z := by
  have hc : A.metric.mixed (A.Φ z) (A.spatialFrame j.succ z)
      (A.T (A.Φ z) + A.spatialFrame 0 z) (A.T (A.Φ z)) = _ :=
    (C.normalSecond_comm (A.Φ z) (A.spatialFrame j.succ z)
      (A.T (A.Φ z) + A.spatialFrame 0 z)).symm
  have ht : C.normalSecond (A.Φ z) (A.spatialFrame j.succ z) (A.T (A.Φ z)) = _ :=
    C.normalSecond_normal (A.Φ z) (A.spatialFrame j.succ z)
  rw [curl,map_sub,sub_apply,A.P_pair C hz _ _ hZ,A.P_pair C hz _ _ hZ,A.push_frame_succ,
    A.push_frame_zero hz,hc,map_add (∇ A.T (A.Φ z)),A.T_deriv C,map_add (g (A.Φ z)),add_apply,
    A.normal_pair_symm C hz 0 j.succ,map_add (C.normalSecond (A.Φ z) (A.spatialFrame j.succ z)),
    ht,C.source_apply]
  simp only [map_add,map_sub,add_apply,sub_apply]
  ring

/-- The spatial trace is independent of the frame and vanishes by the constraint. -/
theorem second_trace (hm : C.Momentum) (hz : z ∈ D) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) :
    ∑ i, g (A.Φ z) (C.normalSecond (A.Φ z) (A.spatialFrame i z) (A.spatialFrame i z)) Z = 0 := by
  have h := C.normal_frame_trace (A.Φ z) (C.normalSecond (A.Φ z)) (A.nullBasis_frame hz)
    (A.nullBasis_apply hz 0)
  simp only [A.nullBasis_apply hz] at h
  have hs : ∑ i : Fin 3, C.normalSecond (A.Φ z) (A.nullTuple z i.succ) (A.nullTuple z i.succ) =
      ∑ i, C.normalSecond (A.Φ z) (A.spatialFrame i z) (A.spatialFrame i z) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change C.normalSecond _ (A.spatialFrame 1 z) (A.spatialFrame 1 z) +
      C.normalSecond _ (A.spatialFrame 2 z) (A.spatialFrame 2 z) +
      C.normalSecond _ (A.spatialFrame 0 z) (A.spatialFrame 0 z) = _
    abel
  have he : ∑ i, g (A.Φ z) (C.normalSecond (A.Φ z) (A.spatialFrame i z) (A.spatialFrame i z)) Z =
      g (A.Φ z) (∑ i, C.normalSecond (A.Φ z) (A.spatialFrame i z) (A.spatialFrame i z)) Z := by
    simp only [map_sum,sum_apply]
  rw [he,← hs,h,C.spatial_expand (A.Φ z) hZ]
  simp only [map_sum,map_smul,sum_apply,smul_eq_mul]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [C.normalSecond_trace (A.Φ z) hm l,mul_zero]

include C in
theorem first_trace (hz : z ∈ D) :
    ∑ i, g (A.Φ z) (∇ A.T (A.Φ z) (A.spatialFrame i z)) (A.spatialFrame i z) = 0 := by
  have h := C.normal_frame_trace (A.Φ z) (C.secondL (A.Φ z)) (A.nullBasis_frame hz)
    (A.nullBasis_apply hz 0)
  simp only [A.nullBasis_apply hz] at h
  have hk : ∑ i : Fin 3, C.secondL (A.Φ z) (C.e i.succ (A.Φ z)) (C.e i.succ (A.Φ z)) = 0 := by
    have he (i : Fin 3) : C.secondL (A.Φ z) (C.e i.succ (A.Φ z)) (C.e i.succ (A.Φ z)) =
        -C.k i i (A.Φ z) := (neg_neg _).symm
    simp only [he,Finset.sum_neg_distrib,C.trace_zero,neg_zero]
  rw [hk,Fin.sum_univ_three] at h
  change C.secondL _ (A.spatialFrame 1 z) (A.spatialFrame 1 z) +
    C.secondL _ (A.spatialFrame 2 z) (A.spatialFrame 2 z) +
    C.secondL _ (A.spatialFrame 0 z) (A.spatialFrame 0 z) = 0 at h
  rw [Fin.sum_univ_three]
  change C.secondL _ (A.spatialFrame 0 z) (A.spatialFrame 0 z) +
    C.secondL _ (A.spatialFrame 1 z) (A.spatialFrame 1 z) +
    C.secondL _ (A.spatialFrame 2 z) (A.spatialFrame 2 z) = 0
  linarith

/-- The trace is the normal electric row. -/
theorem trace_pair (hm : C.Momentum) (hz : z ∈ D) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) : g (A.Φ z) (A.trace z) Z =
      g (A.Φ z) (A.metric.mixed (A.Φ z) (A.spatialFrame 0 z) (A.T (A.Φ z)) (A.T (A.Φ z))) Z +
        C.source (A.Φ z) (A.spatialFrame 0 z) Z := by
  have hc : A.metric.mixed (A.Φ z) (A.spatialFrame 0 z) (A.T (A.Φ z)) (A.T (A.Φ z)) = _ :=
    (C.normalSecond_comm (A.Φ z) (A.spatialFrame 0 z) (A.T (A.Φ z))).symm
  have ht : C.normalSecond (A.Φ z) (A.spatialFrame 0 z) (A.T (A.Φ z)) = _ :=
    C.normalSecond_normal (A.Φ z) (A.spatialFrame 0 z)
  have h₂ := A.second_trace C hm hz hZ
  have h₁ := A.first_trace C hz
  rw [Fin.sum_univ_three] at h₁ h₂
  have hp₁ : A.push z (A.frame z 1) = A.spatialFrame 1 z := A.push_frame_succ 0
  have hp₂ : A.push z (A.frame z 2) = A.spatialFrame 2 z := A.push_frame_succ 1
  rw [trace,Fin.sum_univ_three,map_add,map_add,add_apply,add_apply,A.P_pair C hz _ _ hZ,
    A.P_pair C hz _ _ hZ,A.P_pair C hz _ _ hZ,hp₁,hp₂,A.push_frame_zero hz,hc,
    map_add (∇ A.T (A.Φ z)),A.T_deriv C,map_add (C.normalSecond (A.Φ z)),ht,C.source_apply]
  simp only [LinearMap.add_apply,map_add,map_sub,add_apply,sub_apply]
  linear_combination -h₂ - g (A.Φ z) (C.acceleration (A.Φ z)) Z * h₁

/-- Entries of the curvature of the slice connection. -/
theorem curvatureE_pair (hz : z ∈ D) (i j l : Fin 3) {Z : TangentSpace I (A.Φ z)}
    (hZ : g (A.Φ z) (A.T (A.Φ z)) Z = 0) :
    g (A.Φ z) (A.curvatureE (A.spatialFrame l) z (A.frame z i) (A.frame z j)) Z =
      g (A.Φ z) (A.metric.mixed (A.Φ z) (A.push z (A.frame z i)) (A.push z (A.frame z j))
        (A.spatialFrame l z)) Z +
      g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z i))) (A.spatialFrame l z) *
        g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z j))) Z -
      g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z j))) (A.spatialFrame l z) *
        g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z i))) Z := by
  rw [(A.regular_spatialFrame l).curvatureE_eq (A.spatialFrame_spatial l) hz,map_sub,map_add,
    map_smul,map_smul,sub_apply,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    A.project_pairing _ hZ,A.metric.symm _ (A.spatialFrame l z),
    A.metric.symm _ (A.spatialFrame l z)]

end Curvature.Optical.Cylinder.Data
