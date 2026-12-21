import Curvature.Einstein.State.Basic
import Curvature.Einstein.Reduction

/-!
# State paths for the two-sided evolution

Definition 27.33 (`st:fd029-3:state`). G takes values in the Euclidean
entry subspace. Region membership is tested after decoding into the
operator norm. Integrability of G itself is never assumed.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

/-- Pointwise oriented primitive on the symmetric interval. -/
def primitive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : Field V) : Field V := fun t x => ∫ s in (0:ℝ)..t, u s x

def velocity (U : Field State) : Field E := fun t x => Reduction.row 0 (U t x)

def evolveMetric (G₀ : Domain → E) (U : Field State) : Field E :=
  fun t x => G₀ x + primitive (velocity U) t x

def spatial (Y : Field State) (j : Fin 3) : Field State :=
  fun t x => fderiv ℝ (Y t) x (axis j)

def rhs (G : Field E) (V Y : Field State) : Field State :=
  fun t x => Reduction.B (G t x) (V t x) (V t x) - ∑ j, Reduction.P (G t x) j (spatial Y j t x)

structure StatePath (K L : Region) (T : ℝ) (G : Field E) (U : Field State) : Prop where
  pair : K.Pair L
  time : 0 < T
  cap : T ≤ 1
  continuous : ContinuousOn (Function.uncurry G) (Icc (-T) T ×ˢ univ)
  values : ∀ t ∈ Icc (-T) T, ∀ x, decode (G t x) ∈ L.carrier
  state : Curve (Icc (-T) T) 0 U
  initial : ContDiff ℝ ∞ (G 0)
  integral : ∀ t ∈ Icc (-T) T, G t = evolveMetric (G 0) U t
  gradient : ∀ t ∈ Icc (-T) T, ∀ x, DifferentiableAt ℝ (G t) x ∧
    ∀ j : Fin 3, fderiv ℝ (G t) x (axis j) = Reduction.row j.succ (U t x)

structure SmoothPath (K L : Region) (T : ℝ) (G : Field E) (U : Field State) : Prop
    extends StatePath K L T G U where
  smooth : Curve (Icc (-T) T) ⊤ U

def Solves (T : ℝ) (G : Field E) (V Y : Field State) : Prop :=
  ∀ t ∈ Icc (-T) T, ∀ x, HasDerivWithinAt (fun s => Y s x) (rhs G V Y t x) (Icc (-T) T) t

theorem evolveMetric_initial (G₀ : Domain → E) (U : Field State) : evolveMetric G₀ U 0 = G₀ := by
  funext x
  simp [evolveMetric,primitive]

end Curvature.Einstein.Iteration
