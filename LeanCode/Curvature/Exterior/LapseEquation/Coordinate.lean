import Curvature.Exterior.LapseEquation.Second
import Curvature.Exterior.LapseEquation.Leaf
import Curvature.Initial.Continuity.Frame

/-!
# Maximal lapse in Cartesian slice coordinates

For `st:fd094-1:lapse-size` use the physical inverse-square-root
frame in the squared norm. The Hessian uses only spatial derivatives,
so its value can be read on the original slice, also at a time cap.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.LapseEquation

open Harmonic (X)
open Einstein.BottomConstraints (NormalExtension)
open NormalFoliation (k normSq slice time)
open RicciCoordinates (field form)
open Initial.Continuity (frame invRoot tensorLength norm₂)

variable {p : Parameters} {η : ℝ} {f : Fields} (A : NormalExtension f.S univ f.n f.g)
    {z : Product}

theorem frame_basis {G : Einstein.Mat 3} (hp : G.PosDef) :
    ∃ b : Basis (Fin 3) ℝ X, Observer.OrthoFrame (form G).toBilinForm b ∧
      ∀ i, b i = frame G i := by
  let R := invRoot G
  have hr := isUnit_iff_ne_zero.mpr (Initial.Continuity.invRoot_pos hp).det_pos.ne'
  let e : X ≃ₗ[ℝ] X := LinearEquiv.ofLinear (euclideanOperator R).toLinearMap
    (euclideanOperator R⁻¹).toLinearMap
    (by ext1 v; change euclideanOperator R (euclideanOperator R⁻¹ v) = v
        rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ hr,euclideanOperator_one])
    (by ext1 v; change euclideanOperator R⁻¹ (euclideanOperator R v) = v
        rw [← euclideanOperator_mul,Matrix.nonsing_inv_mul _ hr,euclideanOperator_one])
  let b := (RicciCoordinates.basis 3).map e
  have he (i) : b i = frame G i := by
    rw [show b = _ from rfl,Basis.map_apply,RicciCoordinates.basis_apply]
    rfl
  refine ⟨b,fun i j => ?_,he⟩
  change form G (b i) (b j) = _
  rw [he,he,frame,frame,Initial.Continuity.frame_pairing hp]
  simp [Sobolev.axis,EuclideanSpace.inner_single_right,eq_comm]

theorem square (d : Input p η f) (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    normSq (spatial A) (k (lapse A) (metric A)) z =
      tensorLength (f.spatial z.1) (f.k z.1) z.2 ^ 2 := by
  obtain ⟨b,hb,he⟩ := frame_basis ((d.leaf_metric ht).positive z.2)
  have ho : Observer.OrthoFrame (spatial A z).toBilinForm b := by
    rw [spatial_value A hz ht]
    exact hb
  rw [(block A).normSq_ortho hz b ho,second_form A d hz ht,tensorLength,norm₂,
    Real.sq_sqrt (by positivity)]
  simp only [he]

theorem laplace_value (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    NormalFoliation.laplacian (spatial A) (lapse A) z =
      Chart.scalarLaplace (field (f.spatial z.1)) (f.lapse z.1) z.2 := by
  have hn := ((block A).slice_metric z.1).isOpen.mem_nhds
    (show z.2 ∈ NormalFoliation.sliceDomain (region A) z.1 from hz)
  have he : slice (spatial A) z.1 =ᶠ[𝓝 z.2] field (f.spatial z.1) :=
    mem_of_superset hn fun y hy => spatial_value A (z := (z.1,y)) hy ht
  have hl : slice (lapse A) z.1 =ᶠ[𝓝 z.2] f.lapse z.1 :=
    mem_of_superset hn fun y hy => lapse_value A (z := (z.1,y)) hy ht
  rw [NormalFoliation.laplacian,NormalFoliation.hessian_eq_slice (block A).isOpen
    (block A).lapse hz]
  change Chart.scalarLaplace (slice (spatial A) z.1) (slice (lapse A) z.1) z.2 = _
  unfold Chart.scalarLaplace Chart.metricTrace Chart.scalarHessian Chart.oneFormD Chart.christoffel
  rw [he.eq_of_nhds,he.fderiv_eq (𝕜 := ℝ),hl.fderiv_eq (𝕜 := ℝ),
    (hl.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

theorem coordinate (d : Input p η f) {t : ℝ} (ht : t ∈ Icc 0 f.S) (x : X) :
    Chart.scalarLaplace (field (f.spatial t)) (f.lapse t) x =
      f.lapse t x * tensorLength (f.spatial t) (f.k t) x ^ 2 := by
  obtain ⟨A,hv⟩ := d.geometry.extension (Input.point_mem (f := f) ht x)
  have hz : (t,x) ∈ region A := hv
  have h := (block A).maximal_lapse_of_deriv hz (ricci A d hz ht)
    (by rw [trace_derivative A d hz ht,zero_apply])
  rw [laplace_value A hz ht,lapse_value A hz ht,square A d hz ht] at h
  exact h

end Curvature.Exterior.LapseEquation
