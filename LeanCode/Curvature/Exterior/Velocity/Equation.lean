import Curvature.Exterior.Velocity.Equation.Pushforward

/-!
# Time derivatives of the comparison map and velocity

In Lemma 70.7 (`st:fd094-1:velocity`) the vertical derivative is
the normal derivative multiplied by the rescaled lapse. Use the
within-derivatives of the actual fields on the closed interval. In
the interior these are also ordinary derivatives.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector point metric spacetime)
open Einstein.BottomConstraints (mem_domain)
open Sobolev (axis)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C) {t : ℝ} {y : SpatialVector}

private theorem vertical_maps (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    MapsTo (fun r => point r y) (Icc 0 (width f j)) (source f j) :=
  fun _ ht => mem_domain.mpr ⟨ht,hy⟩

private theorem vertical_derivative (y : SpatialVector) (t : ℝ) :
    HasDerivAt (fun r => point r y) (axis 0) t := by
  rw [← Einstein.spacetime_time]
  exact spacetime.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))

private theorem smooth_velocity : ContDiffOn ℝ ∞ d.V (source f j) := by
  have hd := (Registration.Scalar.smooth_of_germs d.map.extendsAt).fderivWithin d.unique
    (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)
  have hn := (d.input.scaled_data (radius_pos j) c).normal_smooth
  exact hd.clm_apply (hn.mono fun _ h => ⟨h.1,mem_univ _⟩)

theorem continuous_F (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    ContinuousOn (fun r => d.F (point r y)) (Icc 0 (width f j)) :=
  (Registration.Scalar.smooth_of_germs d.map.extendsAt).continuousOn.comp
    (fun r _ => (vertical_derivative y r).continuousAt.continuousWithinAt) (vertical_maps hy)

theorem continuous_V (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    ContinuousOn (fun r => d.V (point r y)) (Icc 0 (width f j)) :=
  d.smooth_velocity.continuousOn.comp
    (fun r _ => (vertical_derivative y r).continuousAt.continuousWithinAt) (vertical_maps hy)

include d in
private theorem vertical_chain {Z : X → X} (hZ : ContDiffOn ℝ ∞ Z (source f j))
    (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    HasDerivWithinAt (fun r => Z (point r y))
      ((f.scaled (radius j) c).n (point t y) •
        fderivWithin ℝ Z (source f j) (point t y) (scaledNormal f j c (point t y)))
      (Icc 0 (width f j)) t := by
  have hx : point t y ∈ source f j := vertical_maps hy ht
  have hp := (d.input.scaled_data (radius_pos j) c).positive (point t y)
    (mem_domain.mpr ⟨ht,mem_univ _⟩)
  have he : (axis 0 : X) =
      (f.scaled (radius j) c).n (point t y) • scaledNormal f j c (point t y) :=
    (smul_inv_smul₀ hp.ne' _).symm
  have hd := (hZ.differentiableOn (by simp) _ hx).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (vertical_derivative y t).hasDerivWithinAt (vertical_maps hy)
  rw [he,map_smul] at hd
  exact hd

theorem hasDerivWithin_F (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    HasDerivWithinAt (fun r => d.F (point r y))
      ((f.scaled (radius j) c).n (point t y) • d.V (point t y)) (Icc 0 (width f j)) t :=
  d.vertical_chain (Registration.Scalar.smooth_of_germs d.map.extendsAt) ht hy

theorem hasDerivWithin_V (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    let z := point t y
    let n := (f.scaled (radius j) c).n z
    HasDerivWithinAt (fun r => d.V (point r y))
      (n • fderivWithin ℝ d.F (source f j) z (f.scaledAcceleration (radius j) c z) -
        n • Chart.christoffel (metric d.G) (d.F z) (d.V z) (d.V z)) (Icc 0 (width f j)) t := by
  have hd := d.vertical_chain d.smooth_velocity ht hy
  rw [d.V_normal_derivative ht hy,smul_sub] at hd
  exact hd

theorem hasDeriv_F (ht : t ∈ Ioo 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    HasDerivAt (fun r => d.F (point r y))
      ((f.scaled (radius j) c).n (point t y) • d.V (point t y)) t :=
  (d.hasDerivWithin_F (Ioo_subset_Icc_self ht) hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem hasDeriv_V (ht : t ∈ Ioo 0 (width f j)) (hy : y ∈ ball (0 : SpatialVector) (1/2)) :
    let z := point t y
    let n := (f.scaled (radius j) c).n z
    HasDerivAt (fun r => d.V (point r y))
      (n • fderivWithin ℝ d.F (source f j) z (f.scaledAcceleration (radius j) c z) -
        n • Chart.christoffel (metric d.G) (d.F z) (d.V z) (d.V z)) t :=
  (d.hasDerivWithin_V (Ioo_subset_Icc_self ht) hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Curvature.Exterior.Comparison
