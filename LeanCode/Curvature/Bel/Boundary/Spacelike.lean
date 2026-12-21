import Curvature.Bel.Boundary.Measure
import Curvature.Geometry.ObserverTensor
import Curvature.Geometry.Gram

/-!
# Signed boundary density of a spacelike hypersurface

Part (a) of `st:bel:boundary`. An orthogonal complement of a unit
timelike vector is positive by the observer scalar product. In
each chart the transverse weight is exactly the induced Riemannian
density. The sign is determined by the actual transverse vector.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

open BoundaryAlgebra
open Sobolev (axis)

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W : Along J j}

omit [IsManifold J 1 N] in
theorem orthogonal_positive (hg : IsLorentzian J g) {p : N} {T v : TangentSpace J p}
    (ht : g p T T = -1) (hv : g p T v = 0) (hn : v ≠ 0) : 0 < g p v v := by
  have hp := hg.observer_positive ht hn
  rw [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply,hg.symm _ v T,hv] at hp
  simpa using hp

namespace Surface

variable (h : Surface I J g j W) (hu : ∀ p, g (j p) (W p) (W p) = -1)
    (C : MetricCoordinates I M) {x : E}

include h

theorem orthogonal (p : M) (u : TangentSpace I p) :
    g (j p) (W p) (mfderiv I J j p u) = 0 :=
  LinearMap.mem_ker.mp (show mfderiv I J j p u ∈
    LinearMap.ker (h.lorentz.toSmoothMetric.flat (j p) (W p)) by
      rw [← h.tangent]
      exact ⟨u,rfl⟩)

include hu

theorem unit_normalized : Normalized g W W := ⟨h.continuous,hu⟩

theorem induced_positive (p) (u : TangentSpace I p) (hn : u ≠ 0) :
    0 < inducedField I J j g p u u :=
  orthogonal_positive h.lorentz (hu p) (h.orthogonal p u)
    ((map_ne_zero_iff _ (h.immersion p)).mpr hn)

theorem spacelike_density (hx : x ∈ C.source) :
    h.density C W x = C.density basis (inducedField I J j g) x := by
  let G := C.form (inducedField I J j g) x
  have hp : 0 < (Chart.gram G basis.toBasis).det :=
    gram_det_positive basis.toBasis G.toBilinForm
      (fun _ _ => h.lorentz.symm _ _ _)
      (fun _ hn => h.induced_positive hu _ _ ((map_ne_zero_iff _ (C.paramD_injective hx)).mpr hn))
  have he : Chart.gram G basis.toBasis =
      Matrix.of (fun i k => h.lorentz.toSmoothMetric.flat _ (columns J j C x i)
        (columns J j C x k)) := by
    ext i k
    simp only [Chart.gram_apply,Matrix.of_apply,basis,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,columns,axis]
    rfl
  change _ = Real.sqrt |(Chart.gram G basis.toBasis).det|
  rw [abs_of_pos hp,he]
  apply weight_spacelike _ _ _ (hu _)
  · exact fun _ => h.orthogonal _ _
  · rw [← he]; exact hp.le

theorem signed_spacelike (hx : x ∈ C.source) :
    let p := C.toFun x
    let L := h.lorentz.toSmoothMetric.flat (j p)
    let d := C.density basis (inducedField I J j g) x
    ∀ o : Orientation ℝ (TangentSpace J (j p)) Slot, ∀ A Z : TangentSpace J (j p),
      (g (j p) (W p) A < 0 → signedDensity L o A Z (columns J j C x) =
        -g (j p) Z (W p) * d) ∧
      (0 < g (j p) (W p) A → signedDensity L o A Z (columns J j C x) =
        g (j p) Z (W p) * d) := by
  have H := h.signed C (h.unit_normalized hu) hx
  rw [h.spacelike_density hu C hx] at H
  exact H

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem spacelike_measure (hg : SmoothMetric I (inducedField I J j g)) :
    h.measure (h.unit_normalized hu) = hg.volumeMeasure basis := by
  symm
  apply h.eq_measure_of_lintegral (h.unit_normalized hu)
  intro D f hf
  rw [hg.volumeMeasure_restrict basis D,(D.weighted basis hg).lintegral_localMeasure hf]
  apply setLIntegral_congr_fun D.source_measurable
  intro y hy
  exact congrArg (fun r => f (D.toFun y) * ENNReal.ofReal r) (h.spacelike_density hu D hy).symm

end Surface
end Curvature.Bel.Boundary
