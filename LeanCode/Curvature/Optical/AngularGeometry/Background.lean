import Curvature.Measure.Coarea.FoliationChart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiation on an optical cut

`st:first-angular:broad-transfer:background`. The derivative of a logarithm, the symmetry of the
second derivative of a `C²` scalar, mixed partials in an open chart, the sum and product rules and
the coordinates given by a function without critical points.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.Background

/-- If `z` has derivative `v` at `t` and `z(t) > 0`, then `log z` has derivative `v/z(t)`. -/
theorem log_derivative {z : ℝ → ℝ} {v t : ℝ} (hz : HasDerivAt z v t) (hp : 0 < z t) :
    HasDerivAt (fun s => Real.log (z s)) (v / z t) t := hz.log hp.ne'

section Second

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}

/-- The second derivative of a scalar of class `C²` at a point is symmetric. -/
theorem second_symmetric (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) v w

theorem derivative_add {A B : E →L[ℝ] ℝ} (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) :
    HasFDerivAt (fun y => f y + g y) (A + B) x := hf.add hg

theorem derivative_mul {A B : E →L[ℝ] ℝ} (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) :
    HasFDerivAt (fun y => f y * g y) (f x • B + g x • A) x := hf.mul hg

theorem derivative_sum {ι : Type*} (S : Finset ι) {F : ι → E → ℝ} {A : ι → E →L[ℝ] ℝ}
    (hF : ∀ i ∈ S, HasFDerivAt (F i) (A i) x) :
    HasFDerivAt (fun y => ∑ i ∈ S, F i y) (∑ i ∈ S, A i) x := .fun_sum hF

/-- The extension by zero of a `C²` scalar on an open set is `C²` at every point of the set. -/
theorem extension_regular {O : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O) (hx : x ∈ O) :
    ContDiffAt ℝ 2 (O.indicator f) x :=
  (hf.congr fun _ hy => indicator_of_mem hy f).contDiffAt (hO.mem_nhds hx)

end Second

section Chart

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

local notation "X" => EuclideanSpace ℝ (Fin m)

/-- The component of a scalar in a chart, extended by zero outside the chart image. -/
def component (χ : OpenPartialHomeomorph M X) (f : M → ℝ) : X → ℝ :=
  χ.target.indicator (f ∘ χ.symm)

/-- The partial derivative in the direction of a coordinate vector. -/
def partialDeriv (i : Fin m) (F : X → ℝ) (x : X) : ℝ := fderiv ℝ F x (EuclideanSpace.single i 1)

theorem component_regular [IsManifold 𝓘(ℝ,X) ∞ M] {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,ℝ) 2 f χ.source) {x : X} (hx : x ∈ χ.target) :
    ContDiffAt ℝ 2 (component χ f) x := by
  refine extension_regular χ.open_target (contMDiffOn_iff_contDiffOn.mp ?_) hx
  exact hf.comp ((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le (by norm_cast))
    χ.mapsTo_symm

/-- The mixed partials of a `C²` scalar agree on the image of a chart. -/
theorem mixed_partials [IsManifold 𝓘(ℝ,X) ∞ M] {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) {f : M → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,ℝ) 2 f χ.source) {x : X} (hx : x ∈ χ.target) (i j : Fin m) :
    partialDeriv i (partialDeriv j (component χ f)) x =
      partialDeriv j (partialDeriv i (component χ f)) x := by
  have h := component_regular hχ hf hx
  have hd : DifferentiableAt ℝ (fderiv ℝ (component χ f)) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (a b : Fin m) : partialDeriv a (partialDeriv b (component χ f)) x =
      fderiv ℝ (fderiv ℝ (component χ f)) x (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ (component χ f) y (EuclideanSpace.single b 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he,he,second_symmetric h]

end Chart

section Levels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M] {U : Set M} {f : M → ℝ}

/-- The model of the coordinates `(y¹,…,y^{m-1})`. -/
abbrev LevelModel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  EuclideanSpace ℝ (Fin (finrank ℝ V - 1))

/-- The splitting of the model into the value of the function and the other coordinates. -/
def scalarSplit (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hm : 2 ≤ finrank ℝ V) : V ≃L[ℝ] ℝ × LevelModel V :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
    omega)

variable (hm : 2 ≤ finrank ℝ V) (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f U)
    (hd : ∀ p ∈ U, mvfderiv 𝓘(ℝ,V) f p ≠ 0)

include ho hf hd

/-- Coordinates `(f,y¹,…,y^{m-1})` exist near every point of U. -/
theorem level_coordinates {p : M} (hp : p ∈ U) :
    ∃ A : Coarea.AdaptedChart U f (scalarSplit V hm), p ∈ A.chart.source :=
  Coarea.adapted_chart _ ho hp hf (LinearMap.surjective (f := (mvfderiv 𝓘(ℝ,V) f p).toLinearMap)
    fun h => hd p hp (ContinuousLinearMap.coe_injective h))

include hm in
/-- The levels of f are embedded. -/
theorem level_embedded (c : ℝ) :
    IsEmbeddedSlice (V := V) ℝ (LevelModel V) {x | x ∈ U ∧ f x = c} :=
  Coarea.embedded_level (scalarSplit V hm) (by rw [finrank_euclideanSpace_fin]; omega) ho hf
    (fun p hp => LinearMap.surjective (f := (mvfderiv 𝓘(ℝ,V) f p).toLinearMap)
      fun h => hd p hp (ContinuousLinearMap.coe_injective h)) c

omit [IsManifold 𝓘(ℝ,V) ∞ M] ho hf hd in
/-- On a level the remaining coordinates `y` form a chart. -/
theorem level_charts {c : ℝ} (hS : IsEmbeddedSlice (V := V) ℝ (LevelModel V)
      {x | x ∈ U ∧ f x = c}) (A : Coarea.AdaptedChart U f (scalarSplit V hm))
    (q : {x | x ∈ U ∧ f x = c}) : letI := hS.charted
    (A.slice c).coordinates q ∈ maximalAtlas 𝓘(ℝ,LevelModel V) ∞ {x | x ∈ U ∧ f x = c} :=
  A.slice_atlas hS q

include hm in
/-- The tangent space of a level is the kernel of `df`. -/
theorem level_tangent {c : ℝ} (hS : IsEmbeddedSlice (V := V) ℝ (LevelModel V)
      {x | x ∈ U ∧ f x = c}) (q : {x | x ∈ U ∧ f x = c}) (v : TangentSpace 𝓘(ℝ,V) q.val) :
    letI := hS.charted
    (∃ w, mfderiv 𝓘(ℝ,LevelModel V) 𝓘(ℝ,V) (Subtype.val : {x | x ∈ U ∧ f x = c} → M) q w = v) ↔
      mvfderiv 𝓘(ℝ,V) f q.val v = 0 := by
  obtain ⟨A,hA⟩ := level_coordinates hm ho hf hd q.property.1
  exact A.tangent_iff hS q hA v

end Levels

end Curvature.Optical.AngularGeometry.Background
