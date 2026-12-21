import Curvature.Einstein.EndWaves.Constraints.Chart

/-!
# The vacuum constraints on the unmodified annulus

For `st:fe001-1:waves`, the canonical pair is the spatial metric and the
negative of the original second form. Symmetry interchanges the two
old slots before differentiation. The zero trace holds throughout the
open patch, so its differential vanishes there as well.
-/

open Filter Module Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.EndWaves

open Atlas
open Weighted (X)
open ConstraintFields
open RicciCoordinates (Γ part)

variable (D : MaximalData) {s Λ : ℝ} (c : Harmonic.ExteriorChart D.metric s Λ)
    {O : Set X} {h k : ConstraintFields.Field}

namespace Constraints

theorem trace_on (hs : O ⊆ c.y.target) (he : EqOn h c.G O) (he' : EqOn k (-c.J D.k) O) :
    EqOn (trace h k) (fun _ => 0) O := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn (hs hx)
  rw [trace,he hx,he' hx]
  exact trace_zero D c hp

theorem hamiltonian_on (ho : IsOpen O) (hs : O ⊆ c.y.target)
    (he : EqOn h c.G O) (he' : EqOn k (-c.J D.k) O) {x : X} (hx : x ∈ O) :
    hamiltonian h k x = 0 := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn (hs hx)
  have hc : scalar h (c.y p) = D.metric.scalar p := by
    rw [scalar,trace,he hx,ricci_local ho he hx]
    exact scalar_eq D c hp
  have hn : normSq h k (c.y p) = Initial.normSq D.metric D.k p := by
    rw [normSq,he hx,he' hx]
    exact normSq_eq D c hp
  rw [hamiltonian,hc,hn,trace_on D c hs he he' hx,(D.constraints p).2.2]
  ring

/-- Differentiate the transposed equality on the entire patch. This
puts the free index in the middle slot of the intrinsic derivative. -/
theorem covariant_reverse (ho : IsOpen O) (hs : O ⊆ c.y.target)
    (he : EqOn h c.G O) (he' : EqOn k (-c.J D.k) O)
    {x : X} (hx : x ∈ O) (i l j : Fin 3) :
    covariant h k i l j x = -c.V (Tensor.ofFormField D.k) 1 ![i,j,l] x := by
  let V := c.V (Tensor.ofFormField D.k) 0
  have heq (a b : Fin 3) : (fun y => k y a b) =ᶠ[𝓝 x] -V ![b,a] := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [he' hy,Pi.neg_apply,Matrix.neg_apply,(second_symm D c (hs hy)).apply b a,
      c.J_eq D.k (hs hy)]
    rfl
  have hpart : part i (fun y => k y l j) x = -part i (V ![j,l]) x := by
    rw [part,part,(heq l j).fderiv_eq (𝕜 := ℝ),fderiv_neg,neg_apply]
  have hval (a b : Fin 3) : k x a b = -V ![b,a] x := (heq a b).eq_of_nhds
  have hΓ (a r q : Fin 3) : Γ h a r q x = c.Γ a r q x := gamma_local ho he a r q hx
  have hu (a : Fin 3) : Function.update ![j,l] 0 a = ![a,l] := by
    funext r
    fin_cases r <;> simp
  have hv (a : Fin 3) : Function.update ![j,l] 1 a = ![j,a] := by
    funext r
    fin_cases r <;> simp
  rw [covariant,hpart,Harmonic.ExteriorChart.Orders.V_step c (second_regular D c) 0
    ![i,j,l] (hs hx),Fin.sum_univ_two]
  change _ = -(part i (V ![j,l]) x -
    ((∑ a, c.Γ a i j x * V (Function.update ![j,l] 0 a) x) +
      ∑ a, c.Γ a i l x * V (Function.update ![j,l] 1 a) x))
  simp only [hΓ,hval,hu,hv,mul_neg,Finset.sum_neg_distrib]
  ring

theorem divergence_on (ho : IsOpen O) (hs : O ⊆ c.y.target)
    (he : EqOn h c.G O) (he' : EqOn k (-c.J D.k) O)
    {x : X} (hx : x ∈ O) (j : Fin 3) : divergence h k j x = 0 := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn (hs hx)
  let b := coordinateBasis c.chart hp Initial.basis
  have hz : Initial.divergence D.metric D.k p (b j) = 0 := by
    rw [(D.constraints p).2.1]
    rfl
  rw [Initial.divergence_components D.metric D.k b, inverse_gram D c hp] at hz
  simp only [divergence,he hx,covariant_reverse D c ho hs he he' hx,mul_neg,
    Finset.sum_neg_distrib]
  rw [neg_eq_zero,← hz,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  have hi : (c.G (c.y p))⁻¹ i l = (c.G (c.y p))⁻¹ l i :=
    (c.inv_symm (hs hx)).apply l i
  rw [hi,Harmonic.ExteriorChart.V,Tensor.inChart_apply _ c.chart hp]
  rfl

end Constraints

/-- Vacuum constraint transfer in Step 3 of `st:fe001-1:waves`.
The actual metric and second form may be altered outside the patch. -/
theorem vacuum_of_maximal (ho : IsOpen O) (hs : O ⊆ c.y.target)
    (he : EqOn h c.G O) (he' : EqOn k (-c.J D.k) O) :
    ConstraintFields.Vacuum O h k := by
  intro x hx
  refine ⟨Constraints.hamiltonian_on D c ho hs he he' hx, fun j => ?_⟩
  have ht := (Constraints.trace_on D c hs he he').eventuallyEq_of_mem (ho.mem_nhds hx)
  rw [momentum,Constraints.divergence_on D c ho hs he he' hx,part,
    ht.fderiv_eq (𝕜 := ℝ),fderiv_const_apply,zero_apply,sub_zero]

end Curvature.Einstein.EndWaves
