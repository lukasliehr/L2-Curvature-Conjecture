import Curvature.Aggregation.GeometricRows.Symbols
import Curvature.Aggregation.PreparedPair.Rows
import Curvature.Optical.HessianProjection.NonaffinityCurrent

/-!
# The common spatial current of two phases

For Lemma `st:fd140-2:compact-adjoint`. The amplitudes on the right are `Div₄(𝒮W/h)` for the slab
and `div_{g_t}(ff'W/h)` for a slice, with `W = N+N'`, `h = 1-s²` and `𝒮 = Yf'+fY'`. For a scalar `R`
which is `C¹` where `h > 0` the product rule and the formula for `Div₄(W/h)` give
`Div₄(RW/h) = (W(R)+R W(log n))/h + R(T+T')` and `div_{g_t}(RW/h) = W(R)/h + R(T+T')` with
`T = tr Θ/h + 2sΘ(V,V)/h² + 2s(1+s)α·V/h²` and `T'` the same expression in the opposite order.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CompactSpatial

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical
open Optical.NormalData (Event)
open Optical.PhaseSlab (slice_symm)
open PreparedPair (nullSlope slopeSum)
open Slab (side)

/-! ### The product rule -/

section Rule

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}

/-- `T = tr Θ/h + 2sΘ(V,V)/h² + 2s(1+s)α·V/h²`, the part of `div_{g_t}(W/h)` with the derivatives of
the normal `N` of the first angle. -/
def currentRate (p : ℝ × M) (θ θ' : A) : ℝ :=
  formTrace D p (Theta P p θ) / sinSq P p θ θ' +
    2 * s P p θ θ' * Theta P p θ (V P p θ θ') (V P p θ θ') / sinSq P p θ θ' ^ 2 +
      2 * s P p θ θ' * (1 + s P p θ θ') * D.slice p (alpha P p θ) (V P p θ θ') /
        sinSq P p θ θ' ^ 2

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- In the opposite order `s` and `h` are the same, and `V` is the vector `U = N-sN'`. -/
theorem opposite_angles (hp : p.1 ∈ J.carrier) (θ θ' : A) : s P p θ' θ = s P p θ θ' ∧
    sinSq P p θ' θ = sinSq P p θ θ' ∧ V P p θ' θ = U P p θ θ' ∧ sumN P p θ' θ = sumN P p θ θ' := by
  have h : s P p θ' θ = s P p θ θ' := slice_symm D hp _ _
  exact ⟨h,by rw [sinSq,sinSq,h],by rw [V,U,h],add_comm _ _⟩

variable (hθ : θ ∈ O) (hθ' : θ' ∈ O) (h₀ : p ∈ domain P θ θ') {R : ℝ × M → ℝ}
    (hR : RegularOn E J 1 R (domain P θ θ'))
include hθ hθ' h₀ hR

/-- `Div₄(RW/h) = (W(R)+R W(log n))/h + R(T+T')` where `h > 0`. -/
theorem div4_current : div4 D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') p =
    (diff J R p ((0:ℝ),sumN P p θ θ') +
        R p * diff J (fun q => Real.log (D.n q)) p ((0:ℝ),sumN P p θ θ')) / sinSq P p θ θ' +
      R p * (currentRate P p θ θ' + currentRate P p θ' θ) := by
  have hp : p.1 ∈ J.carrier := h₀.1.1
  have hΩ : RelOpen J (domain P θ θ') := domain_open P hθ hθ'
  have hr := regular_inverse (m := 1) P hθ hθ' (subset_refl (domain P θ θ'))
  have hW : SliceDiff (fun q => sumN P q θ θ') p :=
    mdifferentiableAt_add_section (E := fun x : M => TangentSpace 𝓘(ℝ,E) x)
      (slice_diff (smooth_normal P hθ) hp) (slice_diff (smooth_normal P hθ') hp)
  have hX : SliceDiff (fun q => (sinSq P q θ θ')⁻¹ • sumN P q θ θ') p :=
    MDifferentiableAt.smul_section (hr.slice hΩ h₀ le_rfl).mdifferentiableAt hW
  have he : (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') =
      fun q => R q • ((sinSq P q θ θ')⁻¹ • sumN P q θ θ') :=
    funext fun q => by rw [smul_smul,div_eq_mul_inv]
  obtain ⟨a₁,a₂⟩ := nonaffinity_current P hθ hθ' h₀
  obtain ⟨b₁,b₂,b₃,-⟩ := opposite_angles P hp θ θ'
  have hs : diff J R p ((0:ℝ),(sinSq P p θ θ')⁻¹ • sumN P p θ θ') =
      (sinSq P p θ θ')⁻¹ * diff J R p ((0:ℝ),sumN P p θ θ') := by
    have h : ((0:ℝ),(sinSq P p θ θ')⁻¹ • sumN P p θ θ') =
        (sinSq P p θ θ')⁻¹ • ((0:ℝ),sumN P p θ θ') := Prod.ext (smul_zero _).symm rfl
    rw [h,map_smul,smul_eq_mul]
  rw [he,div4_smul (D := D) hp hX (hR.slice hΩ h₀ le_rfl).mdifferentiableAt,
    hR.slice_derivative hΩ h₀ le_rfl,hs,a₂,a₁,currentRate,currentRate,b₁,b₂,b₃]
  ring

/-- `div_{g_t}(RW/h) = W(R)/h + R(T+T')` where `h > 0`. -/
theorem sliceDiv_current : sliceDiv D (fun q => (R q / sinSq P q θ θ') • sumN P q θ θ') p =
    diff J R p ((0:ℝ),sumN P p θ θ') / sinSq P p θ θ' +
      R p * (currentRate P p θ θ' + currentRate P p θ' θ) := by
  have h₁ := div4_current P hθ hθ' h₀ hR
  have h₂ : ((0:ℝ),(R p / sinSq P p θ θ') • sumN P p θ θ') =
      (R p / sinSq P p θ θ') • ((0:ℝ),sumN P p θ θ') := Prod.ext (smul_zero _).symm rfl
  rw [div4_log (D := D) h₀.1.1,h₂,map_smul,smul_eq_mul] at h₁
  linear_combination h₁

end Rule

/-! ### The two amplitudes -/

section Amplitudes

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (F G : Event → Sphere → ℝ)

/-- `Div₄(𝒮W/h)` for `𝒮 = YG'+FY'`, `Y = LF+d F`, `W = N+N'` and `h = 1-s²`. -/
def transportDivergence (q : Event) (θ θ' : Sphere) : ℝ :=
  div4 D (fun p => (slopeSum P F G p θ θ' / sinSq P p θ θ') • sumN P p θ θ') q

/-- `div_{g_t}(FG'W/h)` for `W = N+N'` and `h = 1-s²`. -/
def traceDivergence (q : Event) (θ θ' : Sphere) : ℝ :=
  sliceDiv D (fun p => (F p θ * G p θ' / sinSq P p θ θ') • sumN P p θ θ') q

end Amplitudes

end Curvature.Aggregation.CompactSpatial
