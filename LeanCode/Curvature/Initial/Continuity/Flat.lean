import Curvature.Initial.Continuity.Flat.Region
import Curvature.Initial.Continuity.Axes
import Curvature.Initial.Local.Maximal

/-!
# Flat start in arbitrary orthogonal axes

Lemma 45.4, `st:initial-cont:flat-start`. The finite-endpoint
alternative forces the maximal solution past the affine collar.
The bootstrap holds for every admissible constant there.
-/

open Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph
open Parabolic.Continuation (ε₀_pos domain)
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)

namespace Flat
variable {g k : Field} {S : WithTop ℝ}

theorem past (u : Incoming g k S) (D : Local.Prepared 1 g k) :
    ((-1:ℝ) : WithTop ℝ) < S := by
  refine lt_of_le_of_ne (u.greatest (-1) (admissible D)) ?_
  intro he
  subst S
  have ht (s : ℝ) (hs : s ∈ times (-1) ∩ Iio (-1)) :
      s ∈ domain (-2) ((-1:ℝ) : WithTop ℝ) := ⟨hs.1.1,WithTop.coe_lt_coe.mpr hs.2⟩
  refine Local.Maximal.alternative u D (K := 0) one_pos ε₀_pos ?_ ?_ ?_
  · intro s hs
    rw [order_zero u D (ht s ⟨Ico_subset_Icc_self hs,hs.2⟩) hs.2.le,norm_zero]
  · intro s hs y
    rw [slope_zero (agree u D (ht s ⟨Ico_subset_Icc_self hs,hs.2⟩) hs.2.le),norm_zero]
  · intro s hs y
    exact (speed_one u D (ht s ⟨Ico_subset_Icc_self hs,hs.2⟩) hs.2.le y).ge

end Flat

variable {g k : Field} {C ε : ℝ} {Q : Mat 3} {ω : Ambient}

theorem flat_start (h : Prepared C ε g k) (hQ : Qᵀ * Q = 1)
    (hω : euclideanOperator Q (axis 2) = ω) :
    ∃ (S : WithTop ℝ) (u : Incoming (rotate Q g) (rotate Q k) S),
      ((-1:ℝ) : WithTop ℝ) < S ∧
      (∀ {T : WithTop ℝ} (v : Incoming (rotate Q g) (rotate Q k) T),
        S = T ∧ EqOn u.solution.f v.solution.f (strip (domain (-2) (min S T)))) ∧
      Flat.Collar (rotate Q g) (rotate Q k) u.solution.f u.solution.dt ∧
      (∀ w ∈ box (-1),
        let x := Φ u.solution.f w
        phase 0 (times (-1)) u.solution.f x = ⟪euclideanOperator Q x,ω⟫ ∧
        Parabolic.Graph.lapse (rotate Q g) (times (-1)) u.solution.f u.solution.dt x = 1 ∧
        euclideanOperator Q (Parabolic.Graph.normal (rotate Q g) u.solution.f w) = ω ∧
        gauss (rotate Q g) u.solution.f w = 0 ∧
        (∀ c, -1 ≤ c → ∀ v z,
          thetaExt c (rotate Q g) u.solution.f u.solution.dt w v z = 0) ∧
        ∀ i, form (g (euclideanOperator Q x)) ω (frame (g (euclideanOperator Q x)) i) = ω i) ∧
      ∀ D, 1 ≤ D → Bootstrap u ε D (-1) := by
  have hD := (h.rotated hQ).local_data
  obtain ⟨S,⟨u⟩⟩ := Flat.existence hD
  have hs := Flat.past u hD
  have H := Flat.collar u hD hs
  have hp := incoming_prefix u (by norm_num : (-1:ℝ) ∈ Icc (-2:ℝ) 2) hs
  refine ⟨S,u,hs,fun v => ⟨Local.Maximal.eq_endpoint u v,Local.Maximal.unique u hD v⟩,
    H,H.values hp hQ hω,fun _ hA => Flat.bootstrap u hD hs hA⟩

end Curvature.Initial.Continuity
