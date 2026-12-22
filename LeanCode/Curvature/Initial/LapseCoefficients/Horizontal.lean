import Curvature.Initial.LapseCoefficients.Projection

/-!
# Spatial derivatives of the packed graph data

Bound the derivative of the finite-dimensional state first.
The same compact chain rule then treats all spatial coefficients,
including the vertical coordinate speed used for the time estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (spatial)
open NormalLapseEstimate (W)
open LapseBridge (A β ρ)
open IncomingMultipliers (Coordinate)

theorem metric_partial {g : Field} {x : Ambient} (v : Ambient) (i j : Fin 3) :
    |fderiv ℝ g x v i j| ≤ 3 * ‖v‖ * partialLength g x := by
  let L := (RicciCoordinates.coord i j).comp (fderiv ℝ g x)
  have he (r : Fin 3) : |L (axis r)| ≤ partialLength g x := by
    refine ((ConnectionTrace.matrix_entry (grad g x r) i j).trans
      (opNorm_le_frobenius _)).trans (Real.le_sqrt_of_sq_le ?_)
    exact Finset.single_le_sum (f := fun l => ‖grad g x l‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  change |L v| ≤ _
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine (ConnectionTrace.sum_bound (A := ‖v‖ * partialLength g x) (fun r => ?_)).trans_eq
    (by norm_num; ring)
  rw [abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le v r) (he r) (abs_nonneg _) (norm_nonneg _)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "ω" => W c' g' f' dt'
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

def point (_ : TrialPrefix C ε g₀ k₀ Q u b d) (s : ℝ) (y : Plane) := Φ f' (s,y)
def sample (s : ℝ) (y : Plane) :=
  State.pack (g' (point H s y)) (slope f' (s,y)) (Continuity.a g' f' dt' (s,y))

include H hs

theorem sample_mem : sample H s y ∈ State.K := by
  let G := Einstein.symmetric (g' (point H s y))
    (Matrix.isHermitian_iff_isSymm.mp (H.measures.definite _).isHermitian)
  refine ⟨(G,slope f' (s,y),Continuity.a g' f' dt' (s,y)),⟨?_,
    mem_closedBall_zero_iff.mpr (H.slope (s,y) ⟨hs,trivial⟩),?_⟩,rfl⟩
  · intro v
    rw [← Parabolic.Graph.form_dot]
    exact H.measures.bounds _ _
  have hx := H.lapse (s,y) ⟨hs,trivial⟩
  change Continuity.a _ _ _ _ ∈ Set.Icc (1/2:ℝ) 2
  exact ⟨(by norm_num : (1/2:ℝ) ≤ 3/4).trans hx.1,hx.2.trans (by norm_num)⟩

theorem point_smooth : ContDiff ℝ (∞:ℕ∞ω) (point H s) :=
  contDiffOn_univ.mp (H.measures.smooth_graph.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ _ => ⟨hs,trivial⟩)

theorem slope_smooth : ContDiff ℝ (∞:ℕ∞ω) (fun z => slope f' (s,z)) :=
  contDiffOn_univ.mp (H.measures.smooth_slope.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ _ => ⟨hs,trivial⟩)

theorem sample_smooth : ContDiff ℝ (∞:ℕ∞ω) (sample H s) := by
  apply contDiff_pi.mpr
  rintro (⟨i,j⟩|i|_)
  · exact (RicciCoordinates.coord i j).contDiff.comp (H.measures.metric.comp (point_smooth H hs))
  · exact (EuclideanSpace.proj i).contDiff.comp (slope_smooth H hs)
  exact contDiffOn_univ.mp ((H.prefix.smooth_a H.measures.metric H.measures.definite).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun y _ =>
      Continuity.box_mono H.prefix.le_cap (show (s,y) ∈ box b from ⟨hs,trivial⟩))

theorem point_derivative (i : Fin 2) :
    fderiv ℝ (point H s) y (axis i) = X (slope f' (s,y)) i :=
  ((point_smooth H hs).differentiable (by simp) y).lineDeriv_eq_fderiv.symm.trans
    ((H.prefix.spatial_regular.graph_derivative hs y i).lineDeriv)

theorem tilt_bound (i j : Fin 2) :
    |spatial i (fun z => slope f' (s,z) j) y| ≤ 1296 * ω (s,y) := by
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (slope_smooth H hs)).differentiable
    (by simp) y
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  have ht := ConnectionTrace.hessian_bound H.prefix.spatial_regular hw H.measures.metric
    H.measures.definite (H.measures.bounds _) (H.slope _ hw) i j
  rw [ConnectionTrace.size,ConnectionTrace.shape_eq H.prefix (Local.of_radius H.rotated.local_data.toData)
    hw,add_comm] at ht
  have he : spatial i (fun z => slope f' (s,z) j) y = Parabolic.Graph.hessian f' (s,y) i j :=
    hd.lineDeriv_eq_fderiv.symm
  rw [he]
  exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by norm_num))

theorem metric_bound (i : Fin 2) (j l : Fin 3) :
    |spatial i (fun z => g' (point H s z) j l) y| ≤ 1296 * ω (s,y) := by
  have hd := (RicciCoordinates.coord j l).hasFDerivAt.comp y
    (((H.measures.metric.differentiable (by simp) (point H s y)).hasFDerivAt.comp y
      ((point_smooth H hs).differentiable (by simp) y).hasFDerivAt))
  change |fderiv ℝ (RicciCoordinates.coord j l ∘ g' ∘ point H s) y (axis i)| ≤ _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,point_derivative H hs]
  refine (metric_partial (g := g') (x := point H s y) _ j l).trans ?_
  have hi := ConnectionTrace.X_le (H.slope (s,y) ⟨hs,trivial⟩) i
  exact mul_le_mul (by linarith) ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _) (by norm_num)

theorem sample_bound (i : Fin 2) :
    ‖fderiv ℝ (sample H s) y (axis i)‖ ≤ 1296 * ω (s,y) := by
  have hp := W_nonneg H (s := s) y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
  have he := DFunLike.congr_fun (fderiv_apply ((sample_smooth H hs).differentiable (by simp) y) t) (axis i)
  change ‖(fderiv ℝ (sample H s) y (axis i)) t‖ ≤ _
  change _ = (fderiv ℝ (sample H s) y (axis i)) t at he
  rw [← he,Real.norm_eq_abs]
  rcases t with ⟨j,l⟩ | j | _
  · exact metric_bound H hs y i j l
  · exact tilt_bound H hs y i j
  change |spatial i (fun z => Continuity.a g' f' dt' (s,z)) y| ≤ _
  rw [← funext (lapse_eq H hs)]
  exact (spatial_a H hs y i).trans (mul_le_mul (by norm_num)
    (le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _) (by norm_num))

theorem sample_chain (e : Coefficient) (i : Fin 2) :
    |spatial i (e.eval ∘ sample H s) y| ≤ Coefficient.K * 1296 * ω (s,y) := by
  rw [mul_assoc]
  exact (e.apply ((sample_smooth H hs).differentiable (by simp) y) (sample_mem H hs y) _).trans
    (mul_le_mul_of_nonneg_left (sample_bound H hs y i) Coefficient.positive.le)

end Curvature.Initial.LapseCoefficients
