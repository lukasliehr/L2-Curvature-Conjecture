import Curvature.Initial.LapseCoefficients.Tangent

/-!
# Recovering the tangent length from the two spatial derivatives
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (spatial)
open NormalLapseEstimate (W)
open Parabolic.Graph (horizontal)
open Continuity (length projection projected scalarGrad)
open LapseBridge (p)

theorem euclidean {G : Mat 3} (h : EntireGraph.Comparable G) (v : Ambient) :
    ‖v‖ ≤ 2 * length G v := by
  have he : 0 ≤ form G v v := (by positivity : 0 ≤ (1/2:ℝ) * ‖v‖^2).trans (h v).1
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt he]
  nlinarith [(h v).1]

theorem projected_bound {g : Field} {f : Label → ℝ} {w : Label}
    (hg : ∀ x, (g x).PosDef) (hc : EntireGraph.Comparable (g (Φ f w))) (z : Ambient) :
    length (g (Φ f w)) (projection g f w z) ≤
      2 * ∑ i, |form (g (Φ f w)) (projection g f w z) (X (slope f w) i)| := by
  let G := g (Φ f w)
  let V := projection g f w z
  have hn : 0 ≤ length G V := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with he|he
  · exact he.symm.le.trans (by positivity)
  have heq : ∑ i, projected g f w z i • X (slope f w) i = V :=
    Continuity.expand_projection hg z
  have hp : length G V * length G V = form G V V := by
    rw [← sq,length,Real.sq_sqrt]
    exact (by positivity : 0 ≤ (1/2:ℝ) * ‖V‖^2).trans (hc V).1
  apply le_of_mul_le_mul_right _ he
  rw [hp]
  conv_lhs => arg 2; rw [← heq]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  have hi : |projected g f w z i| ≤ 2 * length G V :=
    (PiLp.norm_apply_le V i.castSucc).trans (euclidean hc _)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans_eq (by ring)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "ω" => W c' g' f' dt'
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include H hs

theorem Dq_le :
    DqLength c' g' f' dt' (s,y) ≤ 2 * ∑ i, |spatial i (p H s) y| := by
  simp_rw [spatial_p_eq H hs y]
  exact projected_bound (w := (s,y)) (f := f') H.measures.definite (H.measures.bounds _) _

omit hs in
theorem W_nonneg : 0 ≤ ω (s,y) :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem spatial_a_le (i : Fin 2) : |spatial i (LapseBridge.a H s) y| ≤ constant * ω (s,y) := by
  refine (spatial_a H hs y i).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (zero_le_one.trans constant_one))
  · exact (by norm_num : (2:ℝ) ≤ 1296).trans large
  exact le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Curvature.Initial.LapseCoefficients
