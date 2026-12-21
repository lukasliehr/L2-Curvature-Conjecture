import Curvature.Wave.LeviCivita.Divergence

/-!
# Levi-Civita identities on the wave chart

Lemma 18.13 (`st:wave:levi-civita`). See `torsion_free`, `hessian_apply`
and `hessian_symm` for (1), `parallel_metric` and `parallel_inverse` for
(2), `christoffel_trace` for (3), `divergence_eq` for (4) and
`hessian_trace` for (5). The real operator used in the trace identity
acts on each component of the original Euclidean wave operator.
-/

open Matrix Set
open scoped Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d m : ℕ} (M : CoordinateMetric d) {p : Point d} {φ : Point d → ℝ}

theorem box_smul_const (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ)
    (x : Eucl m) :
    M.box (fun q => φ q • x) p = M.scalarBox φ p • x := by
  have he (i : Fin (d+1)) :
      EqOn (fun q => ∑ j, (ρ (M.g q) * (M.g q)⁻¹ i j) •
        M.domain.derivative j (fun y => φ y • x) q)
        (fun q => (ρ (M.g q) * M.gradient φ q i) • x) M.domain.carrier := by
    intro q hq
    have hh (j) := ((h.has hq j).smul_const x).eq hq
    simp only [hh,gradient,raise,mulVec_apply_eq_sum,differential,Finset.mul_sum,
      Finset.sum_smul,mul_assoc,smul_smul]
  rw [box,scalarBox,densityDivergence,mul_smul,Finset.sum_smul]
  apply congrArg ((ρ (M.g p))⁻¹ • ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hG := gradient_has h hp i
  unfold HasVectorD at hG
  have hD := (M.density_has hp i).mul (hG.entry i)
  rw [hD.eq hp]
  exact ((hD.smul_const x).congr hp (he i)).eq hp

end Curvature.Wave.CoordinateMetric
