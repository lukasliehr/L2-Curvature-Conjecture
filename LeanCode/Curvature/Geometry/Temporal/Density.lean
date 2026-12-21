import Curvature.Geometry.Temporal.Fields
import Curvature.Geometry.VolumeEvolution.Density
import Curvature.Geometry.Time.Regularity
import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Harmonic.Laplacian

/-!
# Evolution of measure under C¹ normal parametrizations

For `st:fd010-1:normal-consequences`, apply the determinant formula
at an included endpoint by extending the matrix entries there with
their tangent lines on the other side. This only uses the prescribed
within-derivatives. On maximal slices the density is constant throughout
the interval and the Borel measures on the label manifold agree.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix
noncomputable section

namespace Curvature.Temporal

open Harmonic (X metricMatrix)
open Atlas Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix path can be prolonged by its tangent line on the other
side of the parameter set. Only differentiability at the given point is used. -/
theorem extend_matrix {A : ℝ → Matrix ι ι ℝ} {C : ι → ι → ℝ}
    {s : ℝ} {U : Set ℝ} (hs : s ∈ U)
    (hA : ∀ i j, HasDerivWithinAt (fun r => A r i j) (C i j) U s) :
    ∃ B : ℝ → Matrix ι ι ℝ, (∀ r ∈ U, B r = A r) ∧
      ∀ i j, HasDerivAt (fun r => B r i j) (C i j) s := by
  classical
  let B := fun r => if r ∈ U then A r else Matrix.of
    fun i j => A s i j + (C i j) * (r-s)
  have he (r) (hr : r ∈ U) : B r = A r := if_pos hr
  have hd (i j) : HasDerivAt (fun r => B r i j) (C i j) s := by
    apply hasDerivWithinAt_univ.mp
    rw [← union_compl_self U]
    apply HasDerivWithinAt.union
    · exact (hA i j).congr (fun r hr => by rw [he _ hr]) (by rw [he _ hs])
    · have hL : HasDerivAt (fun r => A s i j + (C i j) * (r-s)) (C i j) s := by
        simpa using (((hasDerivAt_id' s).sub_const s).const_mul (C i j)).const_add (A s i j)
      exact hL.hasDerivWithinAt.congr (fun r hr => by simp [B,show r ∉ U from hr])
        (by simp [he _ hs])
  exact ⟨B,he,hd⟩

theorem density_derivative_within {A : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ}
    {s a : ℝ} {U : Set ℝ} (hs : s ∈ U) (hp : 0 < (A s).det)
    (hA : ∀ i j, HasDerivWithinAt (fun r => A r i j) (-2*a*K i j) U s) :
    HasDerivWithinAt (fun r => √(A r).det) (-a * ((A s)⁻¹ * K).trace * √(A s).det) U s := by
  obtain ⟨B,he,hd⟩ := extend_matrix (A := A) (C := fun i j => -2*a*K i j) hs hA
  have HH := NormalFoliation.density_derivative (A := B) (K := K) (by rwa [he _ hs]) hd
  rw [he _ hs] at HH
  exact HH.hasDerivWithinAt.congr (fun r hr => by rw [he _ hr]) (by rw [he _ hs])

namespace Parametrization

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ,X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold 𝓘(ℝ,X) ∞ N]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {y : X}

theorem mean_matrix_trace (hχ : χ ∈ maximalAtlas S ∞ N) (s : J) (hy : y ∈ χ.target) :
    ((metricMatrix χ (P.metric s) y)⁻¹ * metricMatrix χ (P.second h s) y).trace =
      P.mean h s (χ.symm y) := by
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  let b := Initial.basis
  have hsym : (metricMatrix χ (P.metric s) (χ x))ᵀ = metricMatrix χ (P.metric s) (χ x) := by
    ext i j
    simp only [Matrix.transpose_apply,metricMatrix,Matrix.of_apply,coefficients_apply hχ hx]
    exact (P.riemannian h s).symm _ _ _
  have hinv := Matrix.transpose_nonsing_inv (metricMatrix χ (P.metric s) (χ x))
  rw [hsym] at hinv
  rw [χ.left_inv hx,mean,Initial.trace_components _ _ (coordinateBasis hχ hx b),
    Initial.inverseGram,(P.riemannian h s).gram_in_chart hχ hx,
    show b = _ from rfl,Matrix.trace]
  change _ = ∑ i, ∑ j, (gram (coefficients χ (P.metric s) (χ x))
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)⁻¹ i j * _
  rw [Harmonic.gram_metricMatrix,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := congrArg (fun A => A j i) hinv
  rw [Matrix.transpose_apply] at hi
  rw [hi]
  simp only [metricMatrix,Matrix.of_apply,coefficients_apply hχ hx,coordinateBasis_apply]
  simp [b,Initial.basis,Sobolev.axis]

theorem density_deriv (hχ : χ ∈ maximalAtlas S ∞ N)
    (hG : ∀ a ∈ J.carrier, ∀ z ∈ χ.target, ∀ i j,
      HasDerivWithinAt (fun s => metricMatrix χ (P.metric s) z i j)
        (-2*lapse I g t (F (a,χ.symm z))*metricMatrix χ (P.second h a) z i j) J.carrier a)
    (s : J) (hy : y ∈ χ.target) :
    HasDerivWithinAt (fun r => √(metricMatrix χ (P.metric r) y).det)
      (-lapse I g t (F (s,χ.symm y)) * P.mean h s (χ.symm y) *
        √(metricMatrix χ (P.metric s) y).det) J.carrier s := by
  rw [← P.mean_matrix_trace h hχ s hy]
  apply density_derivative_within (A := fun r => metricMatrix χ (P.metric r) y)
    (K := metricMatrix χ (P.second h s) y) s.property _ (hG s s.property y hy)
  have hp := Coarea.density_positive (EuclideanSpace.basisFun (Fin 3) ℝ) (P.riemannian h s) hχ hy
  rwa [Coarea.density_formula _ (P.riemannian h s) hχ hy,Harmonic.gram_metricMatrix,
    Real.sqrt_pos] at hp

theorem density_eq (hχ : χ ∈ maximalAtlas S ∞ N)
    (hG : ∀ a ∈ J.carrier, ∀ z ∈ χ.target, ∀ i j,
      HasDerivWithinAt (fun s => metricMatrix χ (P.metric s) z i j)
        (-2*lapse I g t (F (a,χ.symm z))*metricMatrix χ (P.second h a) z i j) J.carrier a)
    (hH : ∀ s : J, ∀ x, P.mean h s x = 0)
    (s r : J) (hy : y ∈ χ.target) :
    √(metricMatrix χ (P.metric s) y).det = √(metricMatrix χ (P.metric r) y).det := by
  let w := fun u => √(metricMatrix χ (P.metric u) y).det
  have hd (u) (hu : u ∈ J.carrier) : HasDerivWithinAt w 0 J.carrier u := by
    have H := P.density_deriv h hχ hG ⟨u,hu⟩ hy
    rwa [hH,mul_zero,zero_mul] at H
  have he (u) (hu : u ∈ J.carrier) : fderivWithin ℝ w J.carrier u = 0 := by
    rw [(hd u hu).hasFDerivWithinAt.fderivWithin (J.uniqueDiff _ hu)]
    simp
  exact J.connected.convex.is_const_of_fderivWithin_eq_zero (f := w)
    (fun u hu => (hd u hu).differentiableWithinAt) he s.property r.property

variable [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem volume_eq (b : OrthonormalBasis ι ℝ X)
    (hG : ∀ χ ∈ maximalAtlas S ∞ N, ∀ a ∈ J.carrier, ∀ z ∈ χ.target, ∀ i j,
      HasDerivWithinAt (fun s => metricMatrix χ (P.metric s) z i j)
        (-2*lapse I g t (F (a,χ.symm z))*metricMatrix χ (P.second h a) z i j) J.carrier a)
    (hH : ∀ s : J, ∀ x, P.mean h s x = 0) (s r : J) :
    (P.riemannian h s).toSmoothMetric.volumeMeasure b =
      (P.riemannian h r).toSmoothMetric.volumeMeasure b := by
  let c := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [(P.riemannian h s).toSmoothMetric.volumeMeasure_basis b c,
    (P.riemannian h r).toSmoothMetric.volumeMeasure_basis b c]
  apply measure_ext_of_open_cover (fun x : N => (chartAt X x).open_source)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_chart_source _ _⟩)
  intro x A _ hs
  let ψ := chartAt X x
  have hψ := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hw : Coarea.weightedVolume c hψ (P.metric s) = Coarea.weightedVolume c hψ (P.metric r) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem ψ.open_target.measurableSet] with z hz
    rw [Coarea.density_formula c (P.riemannian h s) hψ hz,
      Coarea.density_formula c (P.riemannian h r) hψ hz]
    unfold c
    rw [Harmonic.gram_metricMatrix,Harmonic.gram_metricMatrix,P.density_eq h hψ (hG _ hψ) hH s r hz]
  rw [← Measure.restrict_eq_self _ hs,← Coarea.map_chart_symm c (P.riemannian h s) hψ,
    hw,Coarea.map_chart_symm c (P.riemannian h r) hψ,Measure.restrict_eq_self _ hs]

end Parametrization
end Curvature.Temporal
