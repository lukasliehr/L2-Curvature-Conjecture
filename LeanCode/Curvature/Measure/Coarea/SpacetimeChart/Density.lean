import Curvature.Measure.Coarea.SpacetimeChart.Restriction
import Curvature.Measure.Coarea.SpacetimeChart.Single

/-!
# Area, slice and spacetime densities in one adapted chart

For st:coarea:spacetime-chart, apply the one-coordinate identity twice.
The intermediate metric is the one on the given parametrized slice.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.SpacetimeChart
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}
    (X : SpacetimeChart I J t u D) (Q : V ≃L[ℝ] ℝ × Plane)

local notation "S" => 𝓘(ℝ,V)
variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) (r : J)

open Chart
variable [IsManifold I ∞ M]

def areaForm (g : BilinearField I M) (y : E) : Form Plane :=
  pullForm (free D) (X.metricCoordinates.form g y)

def Jarea (g : BilinearField I M) (y : E) : ℝ :=
  Real.sqrt (gram (X.areaForm g y) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).det

include h

theorem free_screen {y : E} (hy : y ∈ X.source) (v : Plane) :
    X.metricCoordinates.paramD y (free D v) ∈ (h.screen (X.toFun y)).plane := by
  apply (h.screen_iff (X.toFun y) _).mpr
  exact ⟨(X.row h.clock X.time hy _).trans (time_free _ _),
    (X.row ((scalar_contMDiff h.smooth_u).of_le (by simp)) X.label hy _).trans (label_free _ _)⟩

theorem area_positive {y : E} (hy : y ∈ X.source) (v : Plane) (hv : v ≠ 0) :
    0 < X.areaForm g y v v := by
  have hn : free D v ≠ 0 := by
    rw [free_apply]
    exact (map_ne_zero_iff _ D.symm.injective).mpr fun h => hv (congrArg Prod.snd h)
  exact h.toTemporalSlab.spatial_positive
    ((h.screen_iff _ _).mp (X.free_screen h hy v)).1
    ((map_ne_zero_iff _ (X.metricCoordinates.paramD_injective hy)).mpr hn)

theorem Jarea_pos {y : E} (hy : y ∈ X.source) : 0 < X.Jarea g y :=
  Real.sqrt_pos.mpr (gram_det_positive _ (X.areaForm g y).toBilinForm
    (fun _ _ => h.metric.symm _ _ _) (X.area_positive h hy))

variable [Nonempty (P r)] [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

omit [IsManifold I ∞ M] in
theorem slice_block {y : V} (hy : y ∈ X.sliceSource Q r) :
    sliceBlock X.metricCoordinates (splitTime D Q) g ((splitTime D Q).symm (r.val,y)) =
      (X.sliceCoordinates Q h r).form (inducedField S I (j r) g) y := by
  ext v w
  exact (X.slice_form Q h r hy v w).symm

omit [IsManifold I ∞ M] in
theorem area_block {y : V} (hy : y ∈ X.sliceSource Q r) :
    sliceBlock (X.sliceCoordinates Q h r) Q (inducedField S I (j r) g) y =
      X.areaForm g ((splitTime D Q).symm (r.val,y)) := by
  ext v w
  change (X.sliceCoordinates Q h r).form (inducedField S I (j r) g) y
    (Q.symm (0,v)) (Q.symm (0,w)) = _
  rw [X.slice_form Q h r hy, splitTime_symm_apply Q 0, splitTime_symm_apply Q 0,
    Q.apply_symm_apply,Q.apply_symm_apply]
  rfl

theorem section_density {y : V} (hy : y ∈ X.sliceSource Q r) :
    let z := (splitTime D Q).symm (r.val,y)
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let B := (X.sliceCoordinates Q h r).form (inducedField S I (j r) g) y
    Real.sqrt (gram B (splitBasis Q e)).det = h.b (X.toFun z) * X.Jarea g z := by
  intro z e B
  let C := X.sliceCoordinates Q h r
  let H := h.toTemporalSlab.slice_metric r
  have Hs := ((scalar_contMDiff h.smooth_u).comp (h.smooth r)).mdifferentiable (by simp) (C.toFun y)
  have he (w) (hw : w ∈ C.source) : (u ∘ (j r)) (C.toFun w) = (Q w).1 := by
    change u (j r ((X.sliceCoordinates Q h r).toFun w)) = _
    rw [X.slice_apply Q h r hw, X.label _ hw]
    change (D ((splitTime D Q).symm _)).1.2 = _
    rw [splitTime_symm_apply, D.apply_symm_apply]
  have hv : |clockSquare S (inducedField S I (j r) g) (u ∘ j r) (C.toFun y)| =
      ((h.b (X.toFun z))⁻¹)^2 := by
    rw [clockSquare,inducedField_apply,h.gradient_slice]
    rw [abs_of_pos (h.grad_pos _),h.grad_sq]
    exact congrArg (fun p => ((h.b p)⁻¹)^2) (X.slice_apply Q h r hy)
  have hp : 0 < (gram B (splitBasis Q e)).det := by
    refine gram_det_positive _ B.toBilinForm (fun _ _ => H.symm _ _ _) (fun v hn => ?_)
    exact H.positive _ _ ((map_ne_zero_iff _ (C.paramD_injective hy)).mpr hn)
  have hh : ∀ v, v ≠ 0 → 0 < sliceBlock C Q (inducedField S I (j r) g) y v v := by
    rw [show sliceBlock C Q _ y = _ from X.area_block Q h r hy]
    exact X.area_positive h hy
  have H₀ := single_density C Q e H.toSmoothMetric hy Hs he hh (h.b_pos _) hv
  rw [show sliceBlock C Q _ y = _ from X.area_block Q h r hy,abs_of_pos hp] at H₀
  exact H₀

theorem adapted_density {y : V} (hy : y ∈ X.sliceSource Q r) :
    let z := (splitTime D Q).symm (r.val,y)
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let b := splitBasis (splitTime D Q) (splitBasis Q e)
    Real.sqrt |(gram (X.metricCoordinates.form g z) b).det| =
      h.n (X.toFun z) * h.b (X.toFun z) * X.Jarea g z := by
  intro z e b
  have H := h.toTemporalSlab.time_density X.metricCoordinates (splitTime D Q)
    (splitBasis Q e) hy X.time
  rw [X.slice_block Q h r hy, X.section_density Q h r hy, ← mul_assoc] at H
  exact H

end Curvature.Coarea.SpacetimeChart
