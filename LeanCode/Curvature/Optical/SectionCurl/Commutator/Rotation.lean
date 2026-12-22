import Curvature.Optical.SectionCurl.Commutator.Rotation.Metric
import Curvature.Optical.SectionCurl.Commutator

/-!
# Rotation of a parallel orthonormal pair

For the last identity of `st:hodge:codazzi`, the derivative slot
of the covariant gradient contributes exactly the term canceled
by transporting a fixed coordinate vector. On a two-dimensional
section the remaining curl is the contraction against the divergence
minus the gradient of the trace.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open Sharp (X)
open Sharp.Frame (Basis₂)
open ClosedData

namespace SectionCurl.Commutator.Metric

variable {J : Time.Domain} {γ : Base → Chart.Form X} {z : Base}
    (h : Metric J γ)
include h

theorem middle (hz : z ∈ strip J) {b : Basis₂}
    (ho : Observer.OrthoFrame (γ z).toBilinForm b) (v w q : X) :
    nablaK J γ z v q w = γ z q (b 0) * nablaK J γ z v (b 0) w +
      γ z q (b 1) * nablaK J γ z v (b 1) w := by
  have he : q = γ z q (b 0) • b 0 + γ z q (b 1) • b 1 := by
    have hh := b.sum_repr q
    rw [Fin.sum_univ_two,← ho.coord,← ho.coord] at hh
    exact hh.symm
  simp only [← h.spatial_K hz]
  conv_lhs => rw [he]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

end SectionCurl.Commutator.Metric

namespace Transported

open SectionCurl.Commutator (strip D Z T Γ B timeVector gradVector nablaK)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d univ x u) {t : ℝ} {e : ℝ → X → Basis₂}

local notation "J" => Time.Domain.closedInterval d.lt

theorem rotation_contraction (ht : t ∈ Icc a c) (y w : X)
    (ho : Observer.OrthoFrame (P.γ (t,y)).toBilinForm (e t y)) :
    nablaK J P.γ (t,y) (e t y 0) w (e t y 1) - nablaK J P.γ (t,y) (e t y 1) w (e t y 0) =
      P.γ (t,y) w (e t y 0) * P.Q e ht y (e t y 1) -
      P.γ (t,y) w (e t y 1) * P.Q e ht y (e t y 0) := by
  have hz : (t,y) ∈ strip J := ClosedData.mem ht
  have h := P.commutator_metric
  rw [h.middle hz ho (e t y 0) (e t y 1) w,h.middle hz ho (e t y 1) (e t y 0) w]
  simp only [Q,Fin.sum_univ_two,← P.nablaK_eq ht]
  ring

theorem rotation_derivative
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (ClosedData.cylinder a c X))
    (ho : ∀ t ∈ Icc a c, ∀ y i j, P.γ (t,y) (e t y i) (e t y j) = if i = j then 1 else 0)
    (hd : ∀ t ∈ Icc a c, ∀ y i, HasDerivWithinAt (fun r => e r y i)
      (-(P.A (t,y) (e t y i))) (Icc a c) t)
    (ht : t ∈ Icc a c) (y w : X) :
    HasDerivWithinAt (fun r => P.rotation e (r,y) w)
      (P.γ (t,y) w (e t y 0) * P.Q e ht y (e t y 1) -
       P.γ (t,y) w (e t y 1) * P.Q e ht y (e t y 0)) (Icc a c) t := by
  let V (i : Fin 2) (z : ℝ × X) := e z.1 z.2 i
  have hv (i) : ContDiffOn ℝ ∞ (V i) (strip J) := hs i
  have hp (i) (z) (hz : z ∈ strip J) : timeVector J P.γ (V i) z = 0 := by
    have hu := (J).uniqueDiff _ hz.1
    have he := ((SectionCurl.Commutator.D_time (hv i) hz).derivWithin hu).symm.trans
      ((hd _ hz.1 z.2 i).derivWithin hu)
    rw [timeVector,P.A_eq hz,he]
    exact neg_add_cancel _
  have hz : (t,y) ∈ strip J := ClosedData.mem ht
  rw [← P.rotation_contraction ht y w (e := e) (ho t ht y)]
  refine (P.commutator_metric.rotation_derivative (hv 0) (hv 1) (hp 0) (hp 1) hz w).congr_of_mem
    ?_ ht
  intro r hr
  have hr' : (r,y) ∈ strip J := ClosedData.mem hr
  unfold rotation SectionCurl.Commutator.rotation gradVector
  rw [SectionCurl.Commutator.D_space (hv 0) hr']
  rfl

end Transported
end Curvature.Optical
