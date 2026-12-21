import Curvature.Wave.LeviCivita.Hessian

/-!
# Raising, lowering and contraction in one direction

First-order calculus used by `st:wave:levi-civita` (5) and
`st:wave:current-identity`. These predicates prescribe actual partial
derivatives of the components, including the two time faces.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} (M : CoordinateMetric d)

def HasVectorD (i : Fin (d+1)) (X : Point d → Vec (d+1)) (V : Vec (d+1)) (p : Point d) :=
  M.domain.HasPartial i X (V - M.Γ p i *ᵥ X p) p

def HasCovectorD (i : Fin (d+1)) (A : Point d → Vec (d+1)) (B : Vec (d+1)) (p : Point d) :=
  M.domain.HasPartial i A (B + (M.Γ p i)ᵀ *ᵥ A p) p

def HasLowerD (i : Fin (d+1)) (Q : Point d → Mat (d+1)) (D : Mat (d+1)) (p : Point d) :=
  M.domain.HasPartial i Q (D + (M.Γ p i)ᵀ * Q p + Q p * M.Γ p i) p

variable {M} {i : Fin (d+1)} {p : Point d} {X A : Point d → Vec (d+1)}
    {V B : Vec (d+1)} {P : Point d → Mat (d+1)} {D : Mat (d+1)}

theorem HasVectorD.eq (h : M.HasVectorD i X V p) (hp : p ∈ M.domain.carrier) :
    M.vectorD X p i = V := by
  rw [vectorD,CoordinateDomain.HasPartial.eq h hp,sub_add_cancel]

theorem HasCovectorD.eq (h : M.HasCovectorD i A B p) (hp : p ∈ M.domain.carrier) :
    M.covectorD A p i = B := by
  rw [covectorD,CoordinateDomain.HasPartial.eq h hp,add_sub_cancel_right]

theorem HasLowerD.eq (h : M.HasLowerD i P D p) (hp : p ∈ M.domain.carrier) :
    M.lowerD P p i = D := by
  rw [lowerD,CoordinateDomain.HasPartial.eq h hp]
  abel

theorem HasVectorD.neg (h : M.HasVectorD i X V p) :
    M.HasVectorD i (fun q => -X q) (-V) p := by
  unfold HasVectorD at *
  rw [Matrix.mulVec_neg,neg_sub_neg,← neg_sub]
  exact h.neg

theorem HasVectorD.lower (h : M.HasVectorD i X V p) (hp : p ∈ M.domain.carrier) :
    M.HasCovectorD i (fun q => lower (M.g q) (X q)) (lower (M.g p) V) p := by
  unfold HasVectorD at h
  have H := ((M.smooth 1).has hp i).mulVec h
  rw [M.compatibility hp,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,mulVec_sub] at H
  unfold HasCovectorD CoordinateMetric.lower
  convert H using 1
  abel

theorem HasCovectorD.raise (h : M.HasCovectorD i A B p) (hp : p ∈ M.domain.carrier) :
    M.HasVectorD i (fun q => raise (M.g q) (A q)) (raise (M.g p) B) p := by
  unfold HasCovectorD at h
  have H := (M.inverse_has hp i).mulVec h
  rw [sub_mulVec,neg_mulVec,← mulVec_mulVec,← mulVec_mulVec,mulVec_add] at H
  unfold HasVectorD CoordinateMetric.raise
  convert H using 1
  abel

theorem HasCovectorD.pairing (h : M.HasCovectorD i A B p) (k : M.HasVectorD i X V p) :
    M.domain.HasPartial i (fun q => A q ⬝ᵥ X q) (B ⬝ᵥ X p + A p ⬝ᵥ V) p := by
  unfold HasCovectorD at h
  unfold HasVectorD at k
  have H := h.dot k
  rw [add_dotProduct,dotProduct_sub,mulVec_transpose,← dotProduct_mulVec] at H
  convert H using 1
  abel

theorem HasLowerD.apply (h : M.HasLowerD i P D p) (k : M.HasVectorD i X V p) :
    M.HasCovectorD i (fun q => P q *ᵥ X q) (D *ᵥ X p + P p *ᵥ V) p := by
  unfold HasLowerD at h
  unfold HasVectorD at k
  have H := h.mulVec k
  rw [add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,mulVec_sub] at H
  unfold HasCovectorD
  convert H using 1
  abel

theorem vector_has (h : M.domain.HasOrder 1 X) (hp : p ∈ M.domain.carrier)
    (i : Fin (d+1)) : M.HasVectorD i X (M.vectorD X p i) p := by
  rw [HasVectorD,vectorD,add_sub_cancel_right]
  exact h.has hp i

theorem hessian_has {φ : Point d → ℝ} (h : M.domain.HasOrder 2 φ)
    (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.HasCovectorD i (M.differential φ) (M.hessian φ p i) p :=
  M.differential_covariant h hp i

theorem gradient_has {φ : Point d → ℝ} (h : M.domain.HasOrder 2 φ)
    (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.HasVectorD i (M.gradient φ) (raise (M.g p) (M.hessian φ p i)) p :=
  (hessian_has h hp i).raise hp

end Curvature.Wave.CoordinateMetric
