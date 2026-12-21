import Curvature.WaveAtlas.Constraints.Chart

/-!
# Constraints on each unaltered wave patch

For `st:fd203-3:cut`, the data can change arbitrarily off the open
patch. Tangential differentiation of the transposed equality uses
symmetry to place the uncontracted index in the middle slot, as in
the intrinsic divergence of the datum.
-/

open Filter Module Set Manifold IsManifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas
open Atlas
open Weighted (X)
open Harmonic (metricMatrix)
open Einstein.ConstraintFields
open Einstein.EndWaves.Constraints (gamma_local ricci_local)
open RicciCoordinates (Γ part)

local notation "I" => 𝓘(ℝ,X)
variable (D : MaximalData) {c : OpenPartialHomeomorph D.M X}
    (hc : c ∈ maximalAtlas I ∞ D.M) {p : D.M} {x : X}

include hc

variable {O : Set X} {h k : Einstein.ConstraintFields.Field}

namespace Constraints
open Harmonic.Buffered

theorem covariant_eq (ho : IsOpen O) (hs : O ⊆ c.target)
    (he : EqOn h (metricMatrix c D.g) O) (hk : EqOn k (metricMatrix c D.k) O)
    (hx : x ∈ O) (i l j : Fin 3) :
    covariant h k i l j x = entries c (nabla D.metric D.k) x i j l := by
  let K := metricMatrix c D.k
  have heq (a b : Fin 3) : (fun y => k y a b) =ᶠ[𝓝 x] fun y => K y b a := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [hk hy,(second_symmetric D hc (hs hy)).apply b a]
  have hpart : part i (fun y => k y l j) x = Extension.Ball.Density.D₁ K x i j l := by
    rw [part,(heq l j).fderiv_eq (𝕜 := ℝ)]
    exact RicciCoordinates.part_coord (((smooth_k hc D.regular).contDiffAt
      (c.open_target.mem_nhds (hs hx))).differentiableAt (by simp)) i j l
  have hval (a b : Fin 3) : k x a b = K x b a := (heq a b).eq_of_nhds
  have hΓ (a r q : Fin 3) : Γ h a r q x = Γ (metricMatrix c D.g) a r q x :=
    gamma_local ho he a r q hx
  rw [covariant,nabla_coord hc D.regular D.metric (hs hx),hpart]
  simp only [hval,hΓ,K]
  ring

theorem divergence_zero (ho : IsOpen O) (hs : O ⊆ c.target)
    (he : EqOn h (metricMatrix c D.g) O) (hk : EqOn k (metricMatrix c D.k) O)
    (hx : x ∈ O) (j : Fin 3) : divergence h k j x = 0 := by
  obtain ⟨p,hp,rfl⟩ := c.surjOn (hs hx)
  let b := coordinateBasis hc hp Initial.basis
  have hz : Initial.divergence D.metric D.k p (b j) = 0 := by
    rw [(D.constraints p).2.1]
    rfl
  rw [Initial.divergence_components D.metric D.k b,inverse_gram D hc hp] at hz
  simp only [divergence,he hx,covariant_eq D hc ho hs he hk hx]
  rw [← hz,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  have hi := (Harmonic.coordinate_metric D.metric hc).symm (hs hx)
  rw [hi.inv.apply l i]
  change _ * Tensor.inChart Initial.basis c (nabla D.metric D.k) Fin.elim0 ![i,j,l] (c p) = _
  rw [Tensor.inChart_apply _ hc hp]
  rfl

end Constraints

theorem constraints {O : Set X} (ho : IsOpen O) (hs : O ⊆ c.target)
    {h k : Einstein.ConstraintFields.Field}
    (he : EqOn h (metricMatrix c D.g) O) (he' : EqOn k (metricMatrix c D.k) O) :
    EqOn (trace h k) (fun _ => 0) O ∧ Einstein.ConstraintFields.Vacuum O h k := by
  have ht : EqOn (trace h k) (fun _ => 0) O := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := c.surjOn (hs hx)
    rw [trace,he hx,he' hx]
    exact Constraints.trace_zero D hc hp
  refine ⟨ht,fun x hx => ⟨?_,fun j => ?_⟩⟩
  · obtain ⟨p,hp,rfl⟩ := c.surjOn (hs hx)
    have hsc : scalar h (c p) = D.metric.scalar p := by
      rw [scalar,trace,he hx,ricci_local ho he hx]
      exact Constraints.scalar_eq D hc hp
    have hn : normSq h k (c p) = Initial.normSq D.metric D.k p := by
      rw [normSq,he hx,he' hx]
      exact Constraints.normSq_eq D hc hp
    rw [hamiltonian,hsc,hn,ht hx,(D.constraints p).2.2]
    ring
  · rw [momentum,Constraints.divergence_zero D hc ho hs he he' hx,part,
      (ht.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ),fderiv_const_apply,zero_apply,
      sub_zero]

end Curvature.WaveAtlas
