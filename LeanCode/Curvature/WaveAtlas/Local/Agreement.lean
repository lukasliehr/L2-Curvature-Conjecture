import Curvature.WaveAtlas.Local.Block
import Curvature.WaveAtlas.InitialJets

/-!
# Comparing initial jets on a common spatial window

The same spatial chart ξ is used for both initial forms.
The lapse is one at time zero. Evolution identifies the time
derivative of each spatial entry, and the scalar clock identity
then fixes the remaining first derivatives.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local
open Sobolev (axis)
open Einstein.NormalFlow (slab box)
open Einstein.CanonicalData (Field sliceIn)
open Einstein.Cap.Normal (pulled)

theorem form_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {θ : OpenPartialHomeomorph Y X} {x : X} {K : Chart.Form X} {k : BilinearField S Y}
    (he : ∀ i j : Fin 3, K (axis i) (axis j) = Harmonic.metricMatrix θ k x i j) :
    K = Curvature.Atlas.coefficients θ k x := by
  apply ContinuousLinearMap.toBilinForm_injective
  apply (LinearMap.BilinForm.toMatrix (RicciCoordinates.basis 3)).injective
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply,
    RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]
  exact he i j

namespace Label
variable {Λ T J : ℝ} {Ω U : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    {P : Patch Λ T J Ω h k G} (A : Label P U) {z : Einstein.X} {x : X} {p : ℝ × X}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {ξ θ : OpenPartialHomeomorph Y X}

theorem reindex (hξ : ξ ∈ maximalAtlas S ∞ Y) (hθ : θ ∈ maximalAtlas S ∞ Y)
    (hU : U ⊆ ξ.target) (hs : MapsTo ξ.symm U θ.source)
    (he : EqOn A.e (θ ∘ ξ.symm) U)
    (K : BilinearField S Y) (hx : x ∈ U) (v w : X) :
    Curvature.Atlas.coefficients θ K (A.e x) (fderiv ℝ A.e x v) (fderiv ℝ A.e x w) =
      Curvature.Atlas.coefficients ξ K x v w := by
  have hh := Curvature.Atlas.coefficients_transition hξ (ξ.map_target (hU hx)) hθ (hs hx) K v w
  rw [ξ.right_inv (hU hx)] at hh
  rw [he hx,(he.eventuallyEq_of_mem (A.open_base.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)]
  exact hh.symm

theorem initial_forms (hξ : ξ ∈ maximalAtlas S ∞ Y) (hθ : θ ∈ maximalAtlas S ∞ Y)
    (hU : U ⊆ ξ.target) (hs : MapsTo ξ.symm U θ.source)
    (he : EqOn A.e (θ ∘ ξ.symm) U) {γ K : BilinearField S Y}
    (hi : ∀ y ∈ U, h (A.e y) = Harmonic.metricMatrix θ γ (A.e y) ∧
      k (A.e y) = Harmonic.metricMatrix θ K (A.e y)) (hx : x ∈ U) :
    A.spatialMetric (0,x) = Curvature.Atlas.coefficients ξ γ x ∧
      NormalFoliation.k A.n A.productMetric (0,x) = Curvature.Atlas.coefficients ξ K x := by
  have hh := form_eq (θ := θ) (x := A.e x) (k := γ) (K := Forms.h G (point 0 (A.e x)))
    (fun i j => by rw [P.h_zero,(hi x hx).1])
  have hk := form_eq (θ := θ) (x := A.e x) (k := K) (K := Forms.k G (point 0 (A.e x)))
    (fun i j => by rw [P.k_zero,(hi x hx).2])
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [A.initial_first hx,hh,A.reindex hξ hθ hU hs he γ hx]
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [A.initial_second hx,hk,A.reindex hξ hθ hU hs he K hx]

theorem spatial_jet (hx : x ∈ U) (i j : Fin 3) :
    Einstein.spatial (Einstein.jet A.g (point 0 x) 0).val i j =
      -2 * NormalFoliation.k A.n A.productMetric (0,x) (axis i) (axis j) := by
  rw [A.initial_velocity hx,A.initial_second hx]

theorem spatial_value (x : X) (i j : Fin 3) :
    Einstein.spatial (A.g (point 0 x)).val i j =
      A.spatialMetric (0,x) (axis i) (axis j) := by
  rw [spatialMetric,Einstein.spacetime_apply,Forms.h_axis]

end Label
end Local
end Curvature.WaveAtlas
