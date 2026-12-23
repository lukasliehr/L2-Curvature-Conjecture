import Curvature.Terminal.WindowBounds.Bounds
import Curvature.Terminal.WindowBounds.Spacetime

/-!
# Curvature and geometric norms from normal coefficients

Lemma `st:fm198-1:coordinate-curvature`. All conclusions on a compact time window `[a,b]` of
positive length in the normal product of a smooth development, in a global chart x of the labels.
The point with the coordinates `(s,y)` is `X_s(x⁻¹(y))`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.WindowBounds

open Bel (ChartPoint)
open Coulomb.Window (SobolevPath)
open Harmonic (X)
open LowReference
open Sobolev (axis)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F) (x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X)

/-- The covariant components `𝐑(F_i,F_j,F_k,F_l)` of the spacetime curvature in the basis
`F = (T,∂₁,∂₂,∂₃)` at the point with the coordinates `(s,y)`. -/
def curvatureComponent (i j k l : Slot) (z : ChartPoint) : ℝ :=
  d.space.slab.metric.toSmoothMetric.four (F (z.1,x.symm z.2)) (coordinateFrame I h t F x z i)
    (coordinateFrame I h t F x z j) (coordinateFrame I h t F x z k) (coordinateFrame I h t F x z l)

theorem curvatureComponent_eq (i j k l : Slot) :
    curvatureComponent d x i j k l = spacetimeJet d x 0 ![i,j,k,l] := by
  funext z
  refine congrArg (d.space.slab.metric.jet 0 (F (z.1,x.symm z.2))) (funext fun a => ?_)
  fin_cases a <;> rfl

variable {d x} {a b Λ ν : ℝ} [MeasurableSpace M] [BorelSpace M]

/-- **Lemma** `st:fm198-1:coordinate-curvature`. On a compact time window of positive length in the
normal product of a smooth development, with the comparison `Λ⁻¹e ≤ g ≤ Λe`, the lapse in `[ν,1]`
and the coefficient paths of all orders:

1. all covariant components of the spacetime curvature in the basis `(T,∂₁,∂₂,∂₃)` are smooth
   paths into every `H^m(dx)`,
2. `𝐃_{∂_t}∂_i = (∂_in)T - nk_i^j∂_j` for the Levi-Civita connection of the spacetime,
3. the geometric window size is bounded on the window,
4. each norm in `C^r(I;H^m(dx))` of a curvature component is bounded by a constant of finitely many
   coefficient norms, and the geometric window size by a constant of Λ and finitely many of them.
   The orders and the constants do not depend on the development, the chart or the window. -/
theorem CoordinateWindow.coordinate_curvature (W : CoordinateWindow d x a b Λ ν) (hd : d.Smooth) :
    (∀ (i j k l : Slot) (m : ℕ),
      SobolevPath a b ⊤ m fun s y => curvatureComponent d x i j k l (s,y)) ∧
    (∃ Z : Fin 3 → ∀ p : M, TangentSpace I p, (∀ i, SmoothField I (Z i)) ∧
      (∀ i, ∀ s ∈ J.carrier, ∀ y : X, Z i (F (s,x.symm y)) =
        mfderiv S₃ I (fun y => F (s,x.symm y)) y (axis i)) ∧
      ∀ s ∈ Icc a b, ∀ (y : X) (i : Fin 3),
        d.space.slab.metric.toSmoothMetric.vectorDerivative (Z i) (F (s,x.symm y))
            (normalVelocity I h t (F (s,x.symm y))) =
          fderiv ℝ (LowReference.chartLapse I h t F x s) y (axis i) •
              normal I h t (F (s,x.symm y)) -
            LowReference.chartLapse I h t F x s y • ∑ j,
              (∑ m, components (LowReference.chartSecond d x s) y i m *
                (components (LowReference.chartMetric d x s) y)⁻¹ m j) •
                  Z j (F (s,x.symm y))) ∧
    (∃ H : ℝ, 0 ≤ H ∧ ∀ s (hs : s ∈ Icc a b),
      d.geometricSize ⟨s,W.subset hs⟩ ≤ ENNReal.ofReal H) ∧
    (∀ (i j k l : Slot) (r m : ℕ) (K : ℝ≥0),
      chartSize d x a b (curvatureOrder 0 ![i,j,k,l] r m) ≤ K →
        sobolevNorm a b r m (fun s y => curvatureComponent d x i j k l (s,y)) ≤
          curvatureConstant 0 ![i,j,k,l] r m K) ∧
    ∀ K : ℝ≥0, chartSize d x a b sizeOrder ≤ K → ∀ s (hs : s ∈ Icc a b),
      d.geometricSize ⟨s,W.subset hs⟩ ≤ ENNReal.ofReal (sizeConstant Λ K) := by
  refine ⟨fun i j k l m => ?_,W.normal_derivative hd,W.size_bounded,fun i j k l r m K hK => ?_,
    fun K hK s hs => W.size_bound hK hs⟩
  · rw [curvatureComponent_eq]
    exact W.curvature_path 0 _ m
  · rw [curvatureComponent_eq]
    exact W.curvature_bound 0 _ r m hK

end Curvature.Terminal.WindowBounds
