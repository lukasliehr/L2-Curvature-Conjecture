import Curvature.WaveAtlas.Atlas.Bounds

/-!
# Translation of all metric and second form entries

The transition to the full end chart has derivative equal to the
identity on the entire ball. The result applies to either tensor
and commutes with every spatial derivative, including order zero.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Layout

open Harmonic (X metricMatrix)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ} (L : Layout Y r R N) (p : Center r R)
    {x : X} (hx : x ∈ ball (0:X) (2*r))

include hx

theorem transition :
    L.Φ ∘ (L.translated p).symm =ᶠ[𝓝 x] fun y => y+p.val := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact L.Φ.right_inv (L.shifted p y hy)

theorem jacobian :
    fderiv ℝ (L.Φ ∘ (L.translated p).symm) x = ContinuousLinearMap.id ℝ X := by
  rw [(L.transition p hx).fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).add_const p.val).fderiv

variable [IsManifold S ∞ Y] (k : BilinearField S Y)

theorem coefficients :
    Atlas.coefficients (L.translated p) k x = Atlas.coefficients L.Φ k (x+p.val) := by
  obtain ⟨z,hz,rfl⟩ := (L.translated p).surjOn hx
  ext u v
  have he : L.translated p z + p.val = L.Φ z := sub_add_cancel _ _
  rw [Atlas.coefficients_transition (L.translated_atlas p) hz L.end_atlas hz.1,
    L.jacobian p hx,he]
  rfl

theorem translated_matrix :
    metricMatrix (L.translated p) k x = metricMatrix L.Φ k (x+p.val) := by
  rw [metricMatrix,metricMatrix,L.coefficients p hx k]

theorem translated_array :
    array (L.translated p) k x = array L.Φ k (x+p.val) := by
  rw [array,array,L.translated_matrix p hx k]

theorem translated_derivative :
    derivative (L.translated p) k x = derivative L.Φ k (x+p.val) := by
  have he : array (L.translated p) k =ᶠ[𝓝 x] fun y => array L.Φ k (y+p.val) :=
    (isOpen_ball.eventually_mem hx).mono fun _ hy => L.translated_array p hy k
  unfold derivative Sobolev.classicalGradient
  rw [he.fderiv_eq,fderiv_comp_add_right]

theorem translated_jet (n : ℕ) :
    iteratedFDeriv ℝ n (array (L.translated p) k) x =
      iteratedFDeriv ℝ n (array L.Φ k) (x+p.val) := by
  have he : array (L.translated p) k =ᶠ[𝓝 x] fun y => array L.Φ k (y+p.val) :=
    (isOpen_ball.eventually_mem hx).mono fun _ hy => L.translated_array p hy k
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_comp_add_right]

end Curvature.WaveAtlas.Layout
