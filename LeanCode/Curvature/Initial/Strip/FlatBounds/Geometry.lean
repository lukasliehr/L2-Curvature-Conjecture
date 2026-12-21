import Curvature.Initial.Strip.Flat

/-!
# Vanishing of the spatial geometry of the affine strip

The zero-size case of `st:PI-regx:forced-strip:theorem` uses the
original Cartesian frame even in a rotated graph chart. The
normal is the constant last axis in that chart. Its derivatives
vanish for any choice of parent interval for the within derivatives.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Strip.Flat
open Parabolic.Graph (Field Ambient Plane Label)
open Sobolev (axis)
open RicciCoordinates (Mat form)
open Continuity (bulk times box covVector christ cartesian frame)
open SpatialBounds (firstN secondN firstLength secondLength normalError partialLength
  induced gammaChange gammaConnection Bγ BγSize planeSup metricSup pointError
  componentError componentSup geometricSum direction)

theorem firstN_zero (c : ℝ) (w : Label) (v : Ambient) :
    firstN c I Prod.fst (fun _ => 1) w v = 0 := by
  have hn : Parabolic.Graph.normal I Prod.fst = fun _ => axis (Fin.last 2) :=
    funext normal_axis
  rw [firstN,covVector,christ_zero,hn,cartesian,fderivWithin_const_apply,_root_.zero_apply,add_zero]

theorem secondN_zero (c : ℝ) (w : Label) (u v : Ambient) :
    secondN c I Prod.fst (fun _ => 1) w u v = 0 := by
  have he : (fun z => firstN c I Prod.fst (fun _ => 1) z v) = fun _ => 0 :=
    funext fun z => firstN_zero c z v
  rw [secondN,he,firstN_zero,covVector,christ_zero,cartesian,
    fderivWithin_const_apply,_root_.zero_apply,add_zero,sub_zero]

theorem firstLength_zero (c : ℝ) (w : Label) :
    firstLength c I Prod.fst (fun _ => 1) w = 0 := by
  simp [firstLength,firstN_zero,Continuity.length]

theorem secondLength_zero (c : ℝ) (w : Label) :
    secondLength c I Prod.fst (fun _ => 1) w = 0 := by
  simp [secondLength,secondN_zero,Continuity.length]

theorem normalError_zero (w : Label) : normalError I Prod.fst w = 0 := by
  have he : Parabolic.Graph.normal I Prod.fst w = axis 2 := normal_axis w
  simp [normalError,he,Continuity.length]

theorem partialLength_zero (x : Ambient) : partialLength I x = 0 := by
  simp [partialLength,grad_zero]

theorem induced_flat (s : ℝ) : induced I Prod.fst s = fun _ => 1 :=
  funext fun y => metric_one (s,y)

theorem gammaChange_zero (w : Label) : gammaChange I Prod.fst w = 0 := by
  rw [gammaChange,induced_flat]
  simp [RicciCoordinates.grad,RicciCoordinates.part]

private theorem flat_connection (G : Chart.Form Plane) (x u v : Plane) :
    Chart.christoffel (fun _ => G) x u v = 0 := by
  have hz : Chart.koszul (fderiv ℝ (fun _ => G) x) u v = 0 := by
    ext z
    simp [Chart.koszul_apply]
  rw [Chart.christoffel_apply,hz,map_zero]

theorem gammaConnection_zero (w : Label) : gammaConnection I Prod.fst w = 0 := by
  simp only [gammaConnection,induced_flat]
  simp [flat_connection]

theorem Bγ_zero (w : Label) : Bγ I Prod.fst w = 0 := by
  rw [Bγ,gammaChange_zero,gammaConnection_zero,zero_add]

theorem BγSize_zero (b : ℝ) : BγSize I Prod.fst b = 0 := by
  have he : Bγ I Prod.fst = 0 := funext Bγ_zero
  have hp (p : ℝ≥0∞) : planeSup b p (0 : Label → ℝ) = 0 := by
    apply le_zero_iff.mp
    refine iSup₂_le fun s _ => ?_
    exact (eLpNorm_zero (p := p) (μ := (volume : Measure Plane)) (ε := ℝ)).le
  rw [BγSize,he,eLpNorm_zero,hp,hp,add_zero,add_zero]

theorem metricSup_zero (b : ℝ) : metricSup I Prod.fst b = 0 := by
  simp [metricSup,metric_one]

theorem pointError_zero (w : Label) : pointError I Prod.fst (fun _ => 1) w = 0 := by
  have hz : form (1 : Mat 3) (axis (Fin.last 2)) (axis 2) = 1 := by
    change form (1 : Mat 3) (axis 2) (axis 2) = 1
    rw [Parabolic.Graph.form_one,real_inner_self_eq_norm_sq,Sobolev.norm_axis,one_pow]
  have hy (i : Fin 2) : form (1 : Mat 3) (axis (Fin.last 2)) (axis i.castSucc) = 0 := by
    rw [Parabolic.Graph.form_one]
    fin_cases i <;> simp [axis,EuclideanSpace.inner_single_right]
  simp only [pointError,normal_axis,slope_zero,weight_one]
  change |form (1 : Mat 3) (axis (Fin.last 2)) (axis 2) - 1| +
    (∑ i : Fin 2, |form (1 : Mat 3) (axis (Fin.last 2)) (axis i.castSucc)|) +
    ‖(0 : Plane)‖ + |(1 : ℝ) - 1| + |(1 : ℝ) - 1| + |w.1-w.1| = 0
  simp only [hz,hy]
  simp

private theorem bulk_vanish (b : ℝ) (g : Field) (p : ℝ≥0∞)
    {u : Label → ℝ} (hu : ∀ w, u w = 0) : bulk b g Prod.fst p u = 0 := by
  have he : u ∘ Parabolic.Graph.labels (times b) Prod.fst = 0 := funext fun _ => hu _
  rw [bulk,he,eLpNorm_zero]

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1)
include hQ

theorem componentError_zero (i : Fin 3) (w : Label) :
    componentError Q I Prod.fst i w = 0 := by
  simp only [componentError,rotate_I hQ,normal_axis]
  change form (1 : Mat 3) (direction Q) (frame 1 i) - direction Q i = 0
  rw [Continuity.frame_one,Parabolic.Graph.form_one]
  simp [axis,EuclideanSpace.inner_single_right]

theorem componentSup_zero (b : ℝ) : componentSup Q I Prod.fst b = 0 := by
  apply le_zero_iff.mp
  refine iSup_le fun i => ?_
  exact (bulk_vanish b _ ⊤ (componentError_zero hQ i)).le

theorem geometricSum_zero (b c : ℝ) :
    geometricSum b c Q I Prod.fst (fun _ => 1) = 0 := by
  simp only [geometricSum,rotate_I hQ]
  rw [bulk_vanish b I 2 (firstLength_zero c),bulk_vanish b I 2 (secondLength_zero c),
    bulk_vanish b I 4 (firstLength_zero c),componentSup_zero hQ,
    bulk_vanish b I ⊤ normalError_zero,metricSup_zero]
  simp

end Curvature.Initial.Strip.Flat
