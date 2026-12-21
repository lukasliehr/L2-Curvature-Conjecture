import Curvature.Einstein.State.Linear

/-!
# Differentiating the normalized first-order equation

Lemma 27.31. Commute the spatial derivatives through the normalized
equation before multiplying by the positive time matrix. The source
and the entire differentiated family have continuous L² lifts.

See `st:fd029-1:normalized-energy`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

variable {T t : ℝ} {K L : Region} {G : Field E} {U V Y : Field State} {k : ℕ∞}

def jetForce (G : Field E) (V Y : Field State) (α : MultiIndex 3) : Field State :=
  fun t x => Reduction.A₀ (G t x) (jets α (rhs G V Y) t x +
    ∑ j, Reduction.P (G t x) j (spatial (jets α Y) j t x))

namespace SmoothPath

variable (h : SmoothPath K L T G V) (hy : Curve (Icc (-T) T) ⊤ Y)
    (he : Solves T G V Y)

include h hy in
theorem force_jets (α : MultiIndex 3) : Curve (Icc (-T) T) ⊤ (jetForce G V Y α) := by
  obtain ⟨ha,_,hp,_⟩ := ((h.toStatePath.boundedJets h.smooth).reduced h.values)
  have hc := (h.toStatePath.rhs_curve h.smooth hy).takeJet α
  have hs := Curve.sum (Finset.univ : Finset (Fin 3))
    (f := fun j t x => Reduction.P (G t x) j (spatial (jets α Y) j t x))
    (fun j _ => ((hy.takeJet α).directional j).clm_apply (hp j))
  exact (hc.add hs).clm_apply ha

include h hy he in
theorem jet_derivative (α : MultiIndex 3) (ht : t ∈ Icc (-T) T) (x : Domain) :
    HasDerivWithinAt (fun s => jets α Y s x) (jets α (rhs G V Y) t x) (Icc (-T) T) t :=
  hy.derivative_jet (h.toStatePath.rhs_curve h.smooth hy) he α ht x

include h hy he in
theorem jet_equation (α : MultiIndex 3) (ht : t ∈ Icc (-T) T) (x : Domain) :
    Reduction.A₀ (G t x) (derivWithin (fun s => jets α Y s x) (Icc (-T) T) t) +
      (∑ j, Reduction.A (G t x) j (spatial (jets α Y) j t x)) = jetForce G V Y α t x := by
  have hi := uniqueDiffOn_Icc (show -T < T by linarith [h.time])
  have hz := Reduction.mem_domain (h.values t ht x)
  rw [(h.jet_derivative hy he α ht x).derivWithin (hi _ ht),jetForce,map_add,map_sum]
  simp only [Reduction.A₀_P hz]

end SmoothPath
end Curvature.Einstein.Iteration
