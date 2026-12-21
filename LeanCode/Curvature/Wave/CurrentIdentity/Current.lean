import Curvature.Wave.CurrentIdentity.Trace

/-!
# Contracting the derivative of the multiplier

For `st:wave:current-identity`, evaluate the contraction on the raised
stress and the covariant derivative of the lowered vector. Symmetry of
the two raised slots gives exactly one half of the full deformation.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d m : ℕ}

theorem raiseBoth_symm {G P : Mat m} (hs : G.IsSymm) (ht : P.IsSymm) :
    (raiseBoth G P).IsSymm := by
  rw [Matrix.IsSymm,raiseBoth,transpose_mul,transpose_mul,hs.inv.eq,ht.eq,Matrix.mul_assoc]

def contraction (R S : Mat m) := ∑ i, ∑ j, R i j * S i j

private theorem contract_symmetrize {R : Mat m} (hs : R.IsSymm) (D : Fin m → Vec m) :
    (∑ i, ∑ j, R i j * D i j) =
      1 / 2 * contraction R (Matrix.of fun i j => D i j + D j i) := by
  have he : (∑ i, ∑ j, R i j * D j i) = ∑ i, ∑ j, R i j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hs.apply i j]
  simp only [contraction,Matrix.of_apply,mul_add,Finset.sum_add_distrib,he]
  ring

variable (M : CoordinateMetric d) {p : Point d}
    {X : Point d → Vec (d+1)} {φ : Point d → ℝ}

theorem multiplier_contraction (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 1 X)
    {P : Mat (d+1)} (hs : P.IsSymm) :
    (∑ i, raise (M.g p) (P *ᵥ M.vectorD X p i) i) =
      1 / 2 * contraction (raiseBoth (M.g p) P) (M.deformation X p) := by
  have he := contract_symmetrize (raiseBoth_symm (M.lorentz p hp).symm hs)
    (M.covectorD (fun q => lower (M.g q) (X q)) p)
  rw [deformation,← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((vector_has h hp i).lower hp).eq hp]
  change ((M.g p)⁻¹ *ᵥ (P *ᵥ M.vectorD X p i)) i =
    (raiseBoth (M.g p) P *ᵥ lower (M.g p) (M.vectorD X p i)) i
  rw [raiseBoth,← mulVec_mulVec,← mulVec_mulVec,lower,mulVec_mulVec (M.vectorD X p i) (M.g p)⁻¹ (M.g p),
    (M.lorentz p hp).left,one_mulVec]

theorem divergence_contraction (P : Point d → Mat (d+1)) (p : Point d) (Y : Vec (d+1)) :
    (∑ i, raise (M.g p) (M.lowerD P p i *ᵥ Y) i) = M.divergenceLower P p ⬝ᵥ Y := by
  simp only [divergenceLower,raise,dotProduct,mulVec_apply_eq_sum,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm

theorem current_has (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ)
    (hx : M.domain.HasOrder 1 X) (i : Fin (d+1)) :
    M.HasVectorD i (M.current φ X)
      (-raise (M.g p) (M.lowerD (M.Q φ) p i *ᵥ X p +
        M.Q φ p *ᵥ M.vectorD X p i)) p := by
  rw [(stress_has h hp i).eq hp]
  exact (((stress_has h hp i).apply (vector_has hx hp i)).raise hp).neg

theorem divergence_current (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ)
    (hx : M.domain.HasOrder 1 X) :
    M.divergence (M.current φ X) p =
      -(M.scalarBox φ p) * (M.differential φ p ⬝ᵥ X p) -
        1 / 2 * contraction (raiseBoth (M.g p) (M.Q φ p)) (M.deformation X p) := by
  have hs : (M.Q φ p).IsSymm := stress_symm (M.lorentz p hp).symm _
  have he (i) := (M.current_has hp h hx i).eq hp
  rw [← M.multiplier_contraction hp hx hs,neg_mul]
  have ht := M.divergence_contraction (M.Q φ) p (X p)
  rw [M.divergence_stress hp h,smul_dotProduct,smul_eq_mul] at ht
  rw [← ht]
  simp only [divergence,he,raise,mulVec_add,Pi.neg_apply,Pi.add_apply,Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  ring

end Curvature.Wave.CoordinateMetric
