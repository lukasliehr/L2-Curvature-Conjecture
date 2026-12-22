import Curvature.Optical.Potential.Geometry.Parallel
import Curvature.Optical.Acceleration.Continuity

/-!
# Time derivatives of the smooth lists

For `st:fd096-1:acceleration-potential`, both differentiated vector
slots pair trivially with the projected tensor after the Christoffel
corrections. The remaining derivative is in the direction nL.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Sharp.Frame.SlabField (vector)
open Coarea (ExtendsAt)

private theorem projected_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Curvature.Chart.Form V) (P : V →L[ℝ] V)
    (hP : ∀ u v, G (P u) (P v) = G u v) (n r : ℝ) (u v u' v' X Y : V)
    (hu : P (u' + n • X) = 0) (hv : P (v' + n • Y) = 0) :
    G u v' + (G u' v + n * r) = n * (r - (G X v + G u Y)) := by
  have ha := hP (u' + n • X) v
  have hb := hP u (v' + n • Y)
  rw [hu,map_zero,zero_apply,map_add,add_apply,map_smul,smul_apply,smul_eq_mul] at ha
  rw [hv,map_zero,map_add,map_smul,smul_eq_mul] at hb
  linarith only [ha,hb]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {χ : OpenPartialHomeomorph M E} {z : ℝ × X}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X
local notation "W" => cylinder 0 s E

variable (e : ℝ → X → Basis₂)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (cylinder 0 s X))
    (hpar : ∀ z ∈ cylinder 0 s X, ∀ i, H.Dt (vector (fun y => e y.1 y.2 i)) z = 0)

include he hpar

theorem list_derivative (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) {K : ℝ × E → Curvature.Chart.Form (ℝ × E)}
    (hK : ExtendsAt ∞ W (H.transport.ΦIn χ z) K)
    (hP : ∀ u v, let w := H.transport.ΦIn χ z
      K w (H.d.projIn χ w u) (H.d.projIn χ w v) = K w u v)
    (i j : Fin 2) {G : ℝ × X → ℝ} (hG : ∀ y ∈ D, H.x y ∈ χ.source →
      G y = K (H.transport.ΦIn χ y) (H.columnIn e χ i y) (H.columnIn e χ j y)) :
    HasDerivWithinAt (fun t => G (t,z.2))
      (H.n z * H.d.gradTwoIn χ K (H.transport.ΦIn χ z)
        (H.d.LIn χ (H.transport.ΦIn χ z)) (H.columnIn e χ i z) (H.columnIn e χ j z))
      (Icc 0 s) z.1 := by
  have hΦ := (H.transport.along hχ (H.on_face hz) hx).df
  have hK' := (hK.regular (H.transport.maps χ hz)).differentiableWithinAt (by simp)
  have hc := hK'.comp z hΦ (H.transport.maps χ)
  have hd (i) := (H.smooth_columnIn e he hχ hz hx i).differentiableWithinAt (by simp)
  have ht := time_derivative ((hc.clm_apply (hd i)).clm_apply (hd j))
  refine HasDerivWithinAt.congr_deriv (ht.congr_of_eventuallyEq_of_mem ?_ hz.1) ?_
  · have hm : MapsTo (fun t => (t,z.2)) (Icc 0 s) D := fun _ h => ClosedData.mem h
    have h₀ : Tendsto (fun t => (t,z.2)) (𝓝[Icc 0 s] z.1) (𝓝[D] z) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin hm
    filter_upwards [h₀.eventually (H.transport.near (H.on_face hz) hx)] with t h
    exact hG _ h.1.1 h.2
  have hv : fderivWithin ℝ (H.transport.ΦIn χ) D z (1,0) =
      H.n z • H.d.LIn χ (H.transport.ΦIn χ z) := H.transport.time_ΦIn hχ (H.on_face hz) hx
  rw [fderivWithin_clm_apply (unique H.d.lt z hz) (hc.clm_apply (hd i)) (hd j),
    fderivWithin_clm_apply (unique H.d.lt z hz) hc (hd i),
    fderivWithin_comp z hK' hΦ (H.transport.maps χ) (unique H.d.lt z hz)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,hv,map_smul,smul_apply,smul_eq_mul]
  exact projected_pair _ _ hP _ _ _ _ _ _ _ _ (H.parallel_columnIn e he hpar hχ hz hx i)
    (H.parallel_columnIn e he hpar hχ hz hx j)

theorem kP_list_derivative (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (i j : Fin 2) :
    HasDerivWithinAt (fun t => bilinear (H.kP (t,z.2)) (e t z.2 i) (e t z.2 j))
      (H.n z * H.d.gradTwoIn χ (H.d.kPIn χ) (H.transport.ΦIn χ z)
        (H.d.LIn χ (H.transport.ΦIn χ z)) (H.transport.ZIn χ z (e z.1 z.2 i))
        (H.transport.ZIn χ z (e z.1 z.2 j))) (Icc 0 s) z.1 := by
  refine H.list_derivative e he hpar hχ hz hx (H.d.kPIn_ext hχ (H.mem hz) hx) ?_ i j
    (G := fun y => bilinear (H.kP y) (e y.1 y.2 i) (e y.1 y.2 j))
    (fun y hy hy' => H.kP_chart hχ hy hy' _ _)
  intro u v
  dsimp only [Transported.ΦIn]
  simp only [H.d.kPIn_apply,H.d.projIn_eq hχ (H.mem hz) hx,
    (H.d.screenIn_valid hχ (H.mem hz) hx).proj_proj]

theorem chi_list_derivative (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (i j : Fin 2) :
    HasDerivWithinAt (fun t => bilinear (H.χ (t,z.2)) (e t z.2 i) (e t z.2 j))
      (H.n z * H.d.gradTwoIn χ (H.d.chiIn χ) (H.transport.ΦIn χ z)
        (H.d.LIn χ (H.transport.ΦIn χ z)) (H.transport.ZIn χ z (e z.1 z.2 i))
        (H.transport.ZIn χ z (e z.1 z.2 j))) (Icc 0 s) z.1 := by
  refine H.list_derivative e he hpar hχ hz hx (H.d.chiIn_ext hχ (H.mem hz) hx) ?_ i j
    (G := fun y => bilinear (H.χ y) (e y.1 y.2 i) (e y.1 y.2 j))
    (fun y hy hy' => H.chi_chart hχ hy hy' _ _)
  intro u v
  dsimp only [Transported.ΦIn]
  simp only [H.d.chiIn_apply,H.d.projIn_eq hχ (H.mem hz) hx,
    (H.d.screenIn_valid hχ (H.mem hz) hx).proj_proj]

end Curvature.Optical.BroadFace.Chart
