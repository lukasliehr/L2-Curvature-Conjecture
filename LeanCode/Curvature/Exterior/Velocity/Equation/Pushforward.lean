import Curvature.Exterior.GraphGeometry.Isometry
import Curvature.Exterior.ScaledEstimates

/-!
# Acceleration along the comparison map

For `st:fd094-1:velocity`, the Hessian of the map appears both in
the derivative of the pushed vector and in the transformation law for
the Christoffel symbols. Compute in ambient representatives and then
restrict the resulting identity to the original time interval.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector point metric)
open Einstein.BottomConstraints (ambient domain mem_domain)

private theorem pushed_acceleration {F N : X → X} {g h : X → Chart.Form X} {D U V : Set X}
    {x : X} (P : Chart.MetricPullbackOn F g h D U V) (hx : x ∈ D)
    (hn : DifferentiableAt ℝ N x) :
    fderiv ℝ (fun y => fderiv ℝ F y (N y)) x (N x) +
        Chart.christoffel h (F x) (fderiv ℝ F x (N x)) (fderiv ℝ F x (N x)) =
      fderiv ℝ F x (fderiv ℝ N x (N x) + Chart.christoffel g x (N x) (N x)) := by
  have hd := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (fun y => fderiv ℝ F y (N y)) x (N x) =
      fderiv ℝ F x (fderiv ℝ N x (N x)) + fderiv ℝ (fderiv ℝ F) x (N x) (N x) :=
    DFunLike.congr_fun (hd.clm_apply hn.hasFDerivAt).fderiv (N x)
  rw [he,map_add (fderiv ℝ F x),P.christoffel_map hx,add_assoc]

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C) {t : ℝ} {y : SpatialVector}

theorem V_normal_derivative (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    let x := point t y
    fderivWithin ℝ d.V (source f j) x (scaledNormal f j c x) =
      fderivWithin ℝ d.F (source f j) x (f.scaledAcceleration (radius j) c x) -
        Chart.christoffel (metric d.G) (d.F x) (d.V x) (d.V x) := by
  intro x
  have hx : x ∈ source f j := mem_domain.mpr ⟨ht,hy⟩
  have hD : x ∈ (f.scaled (radius j) c).D := ⟨ht,mem_univ _⟩
  obtain ⟨A,ha⟩ := (d.input.scaled_data (radius_pos j) c).extension hD
  obtain ⟨F,U,V,hu,ha',P,hf,hd⟩ := d.graph_pullback_extension hx A ha
  have hs : x ∈ source f j ∩ U := ⟨hx,hu⟩
  let N := Einstein.BottomConstraints.normal A.N
  let B : X → X := fun z => fderiv ℝ F z (N z)
  have hN : ContDiffOn ℝ ∞ N A.V :=
    (A.lapse.inv fun z hz => (A.positive z hz).ne').smul contDiffOn_const
  have hn := (hN.contDiffAt (A.openSet.mem_nhds ha)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ B x :=
    ((P.contDiffAt_fderiv hs).differentiableAt (by simp)).clm_apply hn
  have hnormal (z) (hz : z ∈ source f j ∩ U) : N z = scaledNormal f j c z := by
    unfold N
    rw [Einstein.BottomConstraints.normal,A.lapse_eq ⟨⟨hz.1.1,mem_univ _⟩,ha' hz.2⟩]
    rfl
  have he : EqOn B d.V (source f j ∩ U) := by
    intro z hz
    unfold B
    rw [hd hz,hnormal z hz]
    rfl
  have he' : B =ᶠ[𝓝[source f j] x] d.V :=
    he.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (P.source.isOpen.mem_nhds hu)))
  have hacc : fderiv ℝ N x (N x) + Chart.christoffel (ambient A.N A.G) x (N x) (N x) =
      f.scaledAcceleration (radius j) c x :=
    d.input.scaled_acceleration (radius_pos j) c ht A ha
  have h : fderiv ℝ B x (N x) + Chart.christoffel (metric d.G) (F x) (B x) (B x) =
      fderiv ℝ F x (f.scaledAcceleration (radius j) c x) :=
    (pushed_acceleration P hs hn).trans (congrArg (fderiv ℝ F x) hacc)
  rw [hnormal x hs,hf hs,he hs,hd hs] at h
  rw [← he'.fderivWithin_eq_of_mem hx,fderivWithin_eq_fderiv (d.unique x hx) hb]
  exact eq_sub_of_add_eq h

end Curvature.Exterior.Comparison
