import Curvature.Optical.Cylinder.Comparison
import Curvature.Optical.FixedFace.Plane
import Curvature.Optical.FixedFace.Slots

/-!
# The plane energy and the cylinder of a fixed face

For `st:fm109-2:fixed-face-data`. The section areas, the measure `dν_H = n dt dA_t = dV_{h_H}`
and the bulk measure `dt dA_t` of the plane energy are those of the cylinder. On moving section
vectors the connection of the plane energy is the screen projection `∇^P` of the spacetime
connection in every direction of the face, as follows from the Koszul formulas.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ} {z : Base}
  (hs : s ∈ Ioc 0 S)

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs

theorem plane_metric (hz : z ∈ domain s) : ((𝓗).P z.1).g z.2 = (𝓐).γ z :=
  (C.sections_eq v hs hz.1 z.2).trans (C.cylinder_γ v hs hz).symm

theorem plane_n (hz : z ∈ domain s) : (𝓗).n z = (𝓐).n z := (C.cylinder_n v hs hz).symm

theorem plane_density (hz : z ∈ domain s) : ((𝓗).P z.1).ρ z.2 = (𝓐).J z := by
  rw [Heat.Plane.Comparable.ρ,Cylinder.Data.J]
  congr 2
  ext i j
  rw [Heat.Plane.Comparable.matrix,Matrix.of_apply,C.plane_metric v hs hz,Chart.gram_apply]
  simp [Sharp.Frame.basis,Sobolev.axis]

theorem plane_area {t : ℝ} (ht : t ∈ Icc 0 s) : (𝓗).area t = (𝓐).area t := by
  change Measure.withDensity _ _ = Measure.withDensity _ _
  congr 1
  funext y
  rw [← C.plane_density v hs (z := (t,y)) ⟨ht,mem_univ _⟩]

theorem domain_measurable (s : ℝ) : MeasurableSet (domain s) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem plane_μ : (𝓗).μ = (𝓐).bulk := by
  have h : Sharp.slab s = volume.restrict (domain s) := by
    change (volume.restrict (Icc 0 s)).prod volume =
      (volume.prod volume).restrict (Icc 0 s ×ˢ univ)
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  change (Sharp.slab s).withDensity _ = (volume.restrict (domain s)).withDensity _
  rw [h]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (domain_measurable s)] with z hz
  rw [C.plane_density v hs hz]

/-- The measure of the face is `n dt dA_t`, the volume of the cylinder metric. -/
theorem plane_ν : (𝓗).ν = (𝓐).dV := by
  have h : ∀ᵐ z ∂(𝓐).bulk, z ∈ domain s :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (domain_measurable s))
  change (𝓗).μ.withDensity _ = (𝓐).bulk.withDensity _
  rw [C.plane_μ v hs]
  refine withDensity_congr_ae ?_
  filter_upwards [h] with z hz
  rw [C.plane_n v hs hz]

theorem plane_flat (hz : z ∈ domain s) (w w' : X) : (𝓗).flat z w w' = (𝓐).γ z w w' :=
  DFunLike.congr_fun (DFunLike.congr_fun (C.plane_metric v hs hz) w) w'

theorem plane_axes (hz : z ∈ domain s) (i j : Fin 2) :
    ((𝓗).P z.1).g z.2 ((𝓐).axes z i) ((𝓐).axes z j) = if i = j then 1 else 0 := by
  rw [C.plane_metric v hs hz]
  exact (𝓐).axes_ortho hz i j

theorem plane_space (hz : z ∈ domain s) (x : X) :
    fderiv ℝ ((𝓗).P z.1).g z.2 x = fderivWithin ℝ (𝓐).γ (domain s) z (0,x) := by
  have hd := (((𝓐).γ_smooth z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun y : X => ((z.1,y) : Base)) univ (domain s) := fun y _ =>
    ⟨hz.1,mem_univ _⟩
  have h := hd.comp (s := univ) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt
    hm
  rw [hasFDerivWithinAt_univ] at h
  have he : ((𝓗).P z.1).g = (𝓐).γ ∘ fun y : X => ((z.1,y) : Base) := funext fun y =>
    C.plane_metric v hs (z := (z.1,y)) ⟨hz.1,mem_univ _⟩
  rw [he]
  exact DFunLike.congr_fun h.fderiv x

/-- The section part of the cylinder connection is the connection of the plane energy. -/
theorem plane_shift (hz : z ∈ domain s) (V : Base) (w : X) :
    ((𝓐).Γ z V (0,w)).2 = shift (𝓗) z V w := by
  have hγ := C.cylinder_γ v hs hz
  refine (C.gamma_invertible v (times_mem hs hz)).injective ?_
  refine ContinuousLinearMap.ext fun y => ?_
  have h := (𝓐).Γ_pair hz V (0,w) (0,y)
  rw [(𝓐).h_apply,(𝓐).dh_apply hz,(𝓐).dh_apply hz,(𝓐).dh_apply hz] at h
  simp only [mul_zero,zero_add] at h
  have hc := ((𝓗).P z.1).chart.christoffel_lower (mem_univ z.2) V.2 w y
  rw [C.plane_space v hs hz,C.plane_space v hs hz,C.plane_space v hs hz,
    C.plane_metric v hs hz] at hc
  have hV : V = V.1 • ((1,0) : Base) + (0,V.2) := by ext1 <;> simp
  have hd : fderivWithin ℝ (𝓐).γ (domain s) z V w y =
      V.1 * (2 * (𝓐).n z * (𝓐).χ z w y) + fderivWithin ℝ (𝓐).γ (domain s) z (0,V.2) w y := by
    conv_lhs => rw [hV,map_add,map_smul,add_apply,add_apply,smul_apply,smul_apply,
      (𝓐).γ_time hz,smul_eq_mul]
  have hA := C.drift_pair v (times_mem hs hz) w y
  rw [← hγ,← C.cylinder_n v hs hz,← C.cylinder_χ v hs hz] at hA
  rw [hd] at h
  rw [← hγ]
  change _ = (𝓐).γ z (V.1 • C.drift v z w + Chart.christoffel ((𝓗).P z.1).g z.2 V.2 w) y
  rw [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hA,hc]
  linarith

/-- On moving section vectors the connection of the plane energy is the screen projection of the
spacetime connection, in every direction of the face. -/
theorem lift_vectorCov (hz : z ∈ domain s) {Y : Base → X}
    (hY : DifferentiableWithinAt ℝ Y (domain s) z) (V : Base) :
    (𝓐).lift z (vectorCov (𝓗) Y z V) = (𝓐).nablaP (fun y => (𝓐).lift y (Y y)) z V := by
  have hd : fderivWithin ℝ (fun y => ((0:ℝ),Y y)) (domain s) z V =
      (0,fderivWithin ℝ Y (domain s) z V) :=
    DFunLike.congr_fun (((hasFDerivWithinAt_const (0:ℝ) z _).prodMk
      hY.hasFDerivWithinAt).fderivWithin ((𝓐).unique hz)) V
  have hn : ((𝓐).nabla (fun y => (0,Y y)) z V).2 = vectorCov (𝓗) Y z V := by
    rw [Cylinder.Data.nabla,hd,vectorCov,← C.plane_shift v hs hz]
    rfl
  have h := (𝓐).section_formula hz hY V
  rw [Cylinder.Data.identify,hn] at h
  have hp := (𝓐).nablaP_plane (fun y => (𝓐).lift y (Y y)) z V
  have hl := (𝓐).lift_N hz (vectorCov (𝓗) Y z V)
  have hN := (𝓐).N_unit ((𝓐).Φ z)
  set G := metric B ((𝓐).Φ z)
  set ν := Cylinder.N _ (metric B) (clock B) C.u ((𝓐).Φ z)
  set P := (𝓐).nablaP (fun y => (𝓐).lift y (Y y)) z V
  have hP : G P ν = 0 := ((𝓐).metric.symm _ _ _).trans hp.2
  have he := congrArg (fun W => G W ν) h
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hN,hl,hP,mul_one,add_zero,
    zero_add] at he
  rw [he,add_comm] at h
  exact add_right_cancel h

end Curvature.Optical.FixedFace.Charts
