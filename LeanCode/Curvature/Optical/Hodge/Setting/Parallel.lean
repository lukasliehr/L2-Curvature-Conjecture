import Curvature.Optical.Hodge.Setting.Area

/-!
# Parallelism of the section area form

The positive parameter orientation identifies the area density with
the alternating product of the dual frame covectors. Apply metricity
to the fixed test vectors and the parallel frame columns.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Setting

open Sharp (X)
open SectionCurl.Commutator (strip D T timeVector D_time)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Setting s E M) {z : ℝ × X}

local notation "W" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval H.d.lt

theorem area_columns (hz : z ∈ W) (u v : X) :
    H.areaForm z u v =
      H.γ z u (H.e z.1 z.2 0) * H.γ z v (H.e z.1 z.2 1) -
      H.γ z u (H.e z.1 z.2 1) * H.γ z v (H.e z.1 z.2 0) := by
  let e := H.e z.1 z.2
  have he (v : X) : v = H.γ z v (e 0) • e 0 + H.γ z v (e 1) • e 1 := by
    have h := e.sum_repr v
    rw [Fin.sum_univ_two,← (H.ortho hz).coord,← (H.ortho hz).coord] at h
    exact h.symm
  have h₀ (w : X) : H.areaForm z w w = 0 := by
    rw [H.areaForm_apply,Basis.det_apply,Matrix.det_fin_two]
    simp [Basis.toMatrix_apply,mul_comm]
  have h₁ : H.areaForm z (e 0) (e 1) = 1 := H.area_frame hz
  have h₂ : H.areaForm z (e 1) (e 0) = -1 := by
    have h := h₀ (e 0 + e 1)
    rw [map_add (H.areaForm z),add_apply,map_add,map_add,h₀,h₀,h₁] at h
    linarith
  conv_lhs => rw [he u,he v]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₀,h₁,h₂]
  change _ = H.γ z u (e 0) * H.γ z v (e 1) - H.γ z u (e 1) * H.γ z v (e 0)
  ring

theorem dual_derivative (hz : z ∈ W) (i : Fin 2) (u : X) :
    HasDerivWithinAt (fun t => H.γ (t,z.2) u (H.e t z.2 i))
      (H.γ z (H.A z u) (H.e z.1 z.2 i)) (Icc 0 s) z.1 := by
  let V := fun y : ℝ × X => H.e y.1 y.2 i
  have hv : ContDiffOn ℝ ∞ V (strip J₀) := H.parallel.smooth i
  have hu := (J₀).uniqueDiff _ hz.1
  have hd : D J₀ T V z = -(H.A z (V z)) :=
    ((D_time hv hz).derivWithin hu).symm.trans ((H.parallel.derivative z.1 hz.1 z.2 i).derivWithin hu)
  have he := H.P.commutator_metric.metric_pair (contDiffOn_const (c := u)) hv hz
  rw [timeVector,timeVector,H.P.A_eq hz,hd,neg_add_cancel,SectionCurl.Commutator.D_const,
    zero_add,map_zero,add_zero] at he
  exact (D_time ((H.γ_smooth.clm_apply contDiffOn_const).clm_apply hv) hz).congr_deriv he

theorem area_derivative (hz : z ∈ W) (u v : X) :
    HasDerivWithinAt (fun t => H.areaForm (t,z.2) u v)
      (H.areaForm z (H.A z u) v + H.areaForm z u (H.A z v)) (Icc 0 s) z.1 := by
  have hd := ((H.dual_derivative hz 0 u).mul (H.dual_derivative hz 1 v)).sub
    ((H.dual_derivative hz 1 u).mul (H.dual_derivative hz 0 v))
  refine HasDerivWithinAt.congr_deriv (hd.congr_of_mem ?_ hz.1) ?_
  · intro r hr
    exact H.area_columns (ClosedData.mem hr) u v
  · rw [H.area_columns hz,H.area_columns hz]
    ring

theorem Dt_ε (hz : z ∈ W) : H.Dt H.ε z = 0 :=
  ParallelFrame.dt_metric (γ := H.areaForm) (A := H.A) (x := z.2)
    H.d.lt hz.1 (H.area_derivative hz)

end Curvature.Optical.Hodge.Setting
