import Curvature.Aggregation.AssembledError.Operator

/-!
# The classical half-wave with an absolute moment

`st:fm147-1:classical-moment`. On a smooth normal product `J × Σ` let u be jointly smooth by local
extension through both caps, with `𝐠⁻¹(du,du) = 0`. For a datum f with `∫(1+λ)³|f| dξ < ∞` the
half-wave `P[f] = A₁f` is `C³` up to the caps. With `c = □u` and `h = λf`

  `□P[f] = iA_c h`,  `d□P[f] = iA_{dc}h - A_{c du}(λh)`.

The first two derivatives pass under the integral sign, the terms with `λ²` vanish by the eikonal
equation, and the same differentiation applies to `A_c h` with one moment.
-/

open Filter Manifold MeasureTheory Metric Set IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Sphere)
open Initial.Differentiate (unit)
open NormalFoliation.OrientedVolume (timeFirst)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff side_unique)
open Optical.ClosedData (coords)
open Optical.Slab (SmoothParam coord side)
open Optical.SlabCalculus (Regular box box_regular first ofNormal region region_unique second)
open Restart.Completed.Annular (integrand phaseIntegral)
open Sobolev (Domain)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℝ × M}

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : OpenPartialHomeomorph M E}
    {z : ℝ × E}

/-- The value `a` is the absolute integral of f. -/
def IsIntegral (f : Domain 3 → F) (a : F) : Prop := Integrable f volume ∧ a = ∫ ξ, f ξ

theorem IsIntegral.smul {f : Domain 3 → F} {a : F} (h : IsIntegral f a) (c : ℝ) :
    IsIntegral (fun ξ => c • f ξ) (c • a) :=
  ⟨h.1.smul c,by rw [integral_smul,h.2]⟩

theorem IsIntegral.sub {f g : Domain 3 → F} {a b : F} (h : IsIntegral f a) (h' : IsIntegral g b) :
    IsIntegral (fun ξ => f ξ - g ξ) (a - b) :=
  ⟨h.1.sub h'.1,by rw [integral_sub h.1 h'.1,h.2,h'.2]⟩

theorem IsIntegral.sum {ι : Type*} {s : Finset ι} {f : ι → Domain 3 → F} {a : ι → F}
    (h : ∀ i, IsIntegral (f i) (a i)) : IsIntegral (fun ξ => ∑ i ∈ s, f i ξ) (∑ i ∈ s, a i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1,by
    rw [integral_finsetSum _ fun i _ => (h i).1]
    exact Finset.sum_congr rfl fun i _ => (h i).2⟩

omit [InnerProductSpace ℝ E] [ChartedSpace E M] in
theorem first_jet [NormedSpace ℝ E] (hz : z ∈ region J χ) (v : ℝ × M → F) : first J χ v z =
    continuousMultilinearCurryFin1 ℝ (ℝ × E) F
      (iteratedFDerivWithin ℝ 1 (coord χ v) (region J χ) z) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [continuousMultilinearCurryFin1_apply,
    iteratedFDerivWithin_one_apply (region_unique z hz)]
  rfl

omit [InnerProductSpace ℝ E] [ChartedSpace E M] in
theorem second_jet [NormedSpace ℝ E] (hz : z ∈ region J χ) (v : ℝ × M → F) (X Y : ℝ × E) :
    second J χ v z X Y = iteratedFDerivWithin ℝ 2 (coord χ v) (region J χ) z ![X,Y] := by
  rw [iteratedFDerivWithin_two_apply _ region_unique hz]
  rfl

variable [CompleteSpace F] {w : Domain 3 → ℝ × M → F} {P : ℝ × M → F}

omit [InnerProductSpace ℝ E] [ChartedSpace E M] in
/-- The differential of an integral from its first jet. -/
theorem first_integral [NormedSpace ℝ E] (hz : z ∈ region J χ)
    (hi : Integrable (fun ξ => iteratedFDerivWithin ℝ 1 (coord χ (w ξ)) (region J χ) z) volume)
    (he : iteratedFDerivWithin ℝ 1 (coord χ P) (region J χ) z =
      ∫ ξ, iteratedFDerivWithin ℝ 1 (coord χ (w ξ)) (region J χ) z) :
    IsIntegral (fun ξ => first J χ (w ξ) z) (first J χ P z) := by
  let T : ((ℝ × E) [×1]→L[ℝ] F) →L[ℝ] ℝ × E →L[ℝ] F :=
    (continuousMultilinearCurryFin1 ℝ (ℝ × E) F).toContinuousLinearEquiv
  have h (v : ℝ × M → F) : first J χ v z =
      T (iteratedFDerivWithin ℝ 1 (coord χ v) (region J χ) z) := first_jet hz v
  refine ⟨(T.integrable_comp hi).congr (.of_forall fun ξ => (h (w ξ)).symm),?_⟩
  rw [h,he,← T.integral_comp_comm hi]
  exact integral_congr_ae (.of_forall fun ξ => (h (w ξ)).symm)

omit [InnerProductSpace ℝ E] [ChartedSpace E M] in
/-- The second derivatives of an integral from its second jet. -/
theorem second_integral [NormedSpace ℝ E] (hz : z ∈ region J χ)
    (hi : Integrable (fun ξ => iteratedFDerivWithin ℝ 2 (coord χ (w ξ)) (region J χ) z) volume)
    (he : iteratedFDerivWithin ℝ 2 (coord χ P) (region J χ) z =
      ∫ ξ, iteratedFDerivWithin ℝ 2 (coord χ (w ξ)) (region J χ) z) (X Y : ℝ × E) :
    IsIntegral (fun ξ => second J χ (w ξ) z X Y) (second J χ P z X Y) := by
  let T : ((ℝ × E) [×2]→L[ℝ] F) →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × E) F ![X,Y]
  have h (v : ℝ × M → F) : second J χ v z X Y =
      T (iteratedFDerivWithin ℝ 2 (coord χ v) (region J χ) z) := second_jet hz v X Y
  refine ⟨(T.integrable_comp hi).congr (.of_forall fun ξ => (h (w ξ)).symm),?_⟩
  rw [h,he,← T.integral_comp_comm hi]
  exact integral_congr_ae (.of_forall fun ξ => (h (w ξ)).symm)

variable [FiniteDimensional ℝ E]

/-- The wave operator passes under an integral whose first two jets do. -/
theorem box_integral [IsManifold 𝓘(ℝ,E) ∞ M] (D : NormalSlab J E M)
    (hp : p.1 ∈ J.carrier)
    (h : ∀ j ≤ 2, Integrable (fun ξ => iteratedFDerivWithin ℝ j (coord (chartAt E p.2) (w ξ))
        (region J (chartAt E p.2)) (coords (chartAt E p.2) p)) volume ∧
      iteratedFDerivWithin ℝ j (coord (chartAt E p.2) P) (region J (chartAt E p.2))
        (coords (chartAt E p.2) p) = ∫ ξ, iteratedFDerivWithin ℝ j
          (coord (chartAt E p.2) (w ξ)) (region J (chartAt E p.2)) (coords (chartAt E p.2) p)) :
    IsIntegral (fun ξ => box D (w ξ) p) (box D P p) := by
  have hz := preferred_region (E := E) hp
  have h₁ := first_integral hz (h 1 (by norm_num)).1 (h 1 (by norm_num)).2
  have h₂ := second_integral hz (h 2 le_rfl).1 (h 2 le_rfl).2
  have h₃ (X : ℝ × E) : IsIntegral (fun ξ => first J (chartAt E p.2) (w ξ)
      (coords (chartAt E p.2) p) X) (first J (chartAt E p.2) P (coords (chartAt E p.2) p) X) :=
    ⟨(ContinuousLinearMap.apply ℝ F X).integrable_comp h₁.1,by
      rw [h₁.2]
      exact ((ContinuousLinearMap.apply ℝ F X).integral_comp_comm h₁.1).symm⟩
  let e := Module.finBasisOfFinrankEq ℝ E D.dimension
  have hb (v : ℝ × M → F) : box D v p = ∑ a, ∑ b,
      ((ofNormal D).matrix e (chartAt E p.2) (coords (chartAt E p.2) p))⁻¹ a b •
        (second J (chartAt E p.2) v (coords (chartAt E p.2) p) (timeFirst e a) (timeFirst e b) -
          ∑ c, (ofNormal D).christoffel e (chartAt E p.2) c a b (coords (chartAt E p.2) p) •
            first J (chartAt E p.2) v (coords (chartAt E p.2) p) (timeFirst e c)) := rfl
  simp only [hb]
  exact .sum fun a => .sum fun b => ((h₂ _ _).sub (.sum fun c => (h₃ _).smul _)).smul _

end Jets
end Curvature.Aggregation.AssembledError
