import Curvature.Wave.LeviCivita.Parallel

/-!
# Mixed derivatives and the scalar Hessian

For `st:wave:levi-civita` (1). Extend equality of the two continuous
mixed derivatives from the interior to the entire relative chart.
-/

open Filter Matrix Set
open scoped Matrix Topology
noncomputable section

namespace Curvature.Wave

variable {d : ℕ} {φ : Point d → ℝ} {p : Point d}

namespace CoordinateDomain

variable {O : CoordinateDomain d}

private theorem mixed_interior (h : O.HasOrder 2 φ) (hp : p ∈ interior O.carrier)
    (i j : Fin (d+1)) :
    O.derivative i (O.derivative j φ) p =
      Sobolev.directional [Mixed.slabAxis i,Mixed.slabAxis j] φ p := by
  have he : O.derivative j φ =ᶠ[𝓝 p] (fun q => fderiv ℝ φ q (Mixed.slabAxis j)) := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    rw [h.eq_fderiv (interior_subset hq),fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hq)]
  rw [(h.derivative j).eq_fderiv (interior_subset hp),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp),he.fderiv_eq]
  rfl

theorem mixed_commute (h : O.HasOrder 2 φ) (i j : Fin (d+1)) :
    EqOn (O.derivative i (O.derivative j φ)) (O.derivative j (O.derivative i φ)) O.carrier := by
  refine EqOn.of_subset_closure ?_ ((h.derivative j).cont_derivative i)
    ((h.derivative i).cont_derivative j) interior_subset O.dense_interior
  intro q hq
  rw [mixed_interior h hq,mixed_interior h hq]
  have hc : ContDiffOn ℝ 2 φ O.carrier := by simpa using h.joint
  exact mixed_commute_open isOpen_interior (hc.mono interior_subset) _ _ hq

end CoordinateDomain

namespace CoordinateMetric

open CoordinateDomain

variable (M : CoordinateMetric d)

theorem differential_has (h : M.domain.HasOrder 2 φ) (hp : p ∈ M.domain.carrier)
    (i : Fin (d+1)) :
    M.domain.HasPartial i (M.differential φ)
      (fun j => M.domain.derivative i (M.domain.derivative j φ) p) p :=
  partial_vec fun j => (h.derivative j).has hp i

theorem hessian_apply (h : M.domain.HasOrder 2 φ) (hp : p ∈ M.domain.carrier)
    (i j : Fin (d+1)) :
    M.hessian φ p i j = M.domain.derivative i (M.domain.derivative j φ) p -
      ∑ k, M.Γ p i k j * M.domain.derivative k φ p := by
  rw [hessian,Matrix.of_apply,covectorD,(M.differential_has h hp i).eq hp]
  rfl

theorem hessian_symm (h : M.domain.HasOrder 2 φ) (hp : p ∈ M.domain.carrier) :
    (M.hessian φ p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,hessian_apply M h hp,hessian_apply M h hp,
    mixed_commute h j i hp]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => by rw [M.torsion_free hp j i k])

theorem differential_covariant (h : M.domain.HasOrder 2 φ) (hp : p ∈ M.domain.carrier)
    (i : Fin (d+1)) :
    M.domain.HasPartial i (M.differential φ)
      (M.hessian φ p i + (M.Γ p i)ᵀ *ᵥ M.differential φ p) p := by
  change M.domain.HasPartial i _ (M.covectorD (M.differential φ) p i + _) p
  rw [covectorD,sub_add_cancel,(M.differential_has h hp i).eq hp]
  exact M.differential_has h hp i

end CoordinateMetric
end Curvature.Wave
