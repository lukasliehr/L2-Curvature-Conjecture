import Curvature.Cartan.Slab.Potential
import Curvature.LowReference.Export.Frame
import Curvature.Strategy.Reference.Bootstrap

/-!
# The potential of an export

For definition `st:fd180-6:export`. The potential of the selected product is given by its
independent lowered entries. Raise the first slot with the fixed Lorentz signs, so that the row
zero changes its sign, and put `B_l^q = Q B_l Q`. The spatial frame is unchanged, so the curl of the
exported potential is `Q (curl B)_i Q`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Export

open Cartan (Potential)
open Connection (Mat Setting Skew lower)
open Strategy (Pair Slab)

local notation "A₄" => 𝓡∂ 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

section Raise

theorem raised_smooth {V : Fin 3 × Pair → M → ℝ} (hV : ∀ a, SmoothScalar A₄ (V a)) (l : Fin 3)
    (α β : Fin 4) : SmoothScalar A₄ fun p => Slab.skew (fun a => V (l,a) p) α β := by
  unfold Slab.skew
  split_ifs with h₁ h₂
  · exact hV _
  · exact (hV _).neg
  · exact SmoothScalar.constant 0

/-- The mixed matrices with the given independent lowered entries. -/
def raised {V : Fin 3 × Pair → M → ℝ} (hV : ∀ a, SmoothScalar A₄ (V a)) : Potential A₄ M where
  B l p := Matrix.of fun α β => Connection.sign α * Slab.skew (fun a => V (l,a) p) α β
  smooth l α β := (SmoothScalar.constant (Connection.sign α)).mul (raised_smooth hV l α β)
  skew l p α β := by
    have h (α β : Fin 4) : lower (Matrix.of fun α β => Connection.sign α *
        Slab.skew (fun a => V (l,a) p) α β) α β = Slab.skew (fun a => V (l,a) p) α β := by
      change Connection.sign α * (Connection.sign α * _) = _
      rw [← mul_assoc,Connection.sign_mul,one_mul]
    rw [h,h,Slab.skew_symm]

variable {V : Fin 3 × Pair → M → ℝ} (hV : ∀ a, SmoothScalar A₄ (V a))

theorem raised_lower (l : Fin 3) (p : M) (α β : Fin 4) :
    lower ((raised hV).B l p) α β = Slab.skew (fun a => V (l,a) p) α β := by
  change Connection.sign α * (Connection.sign α * _) = _
  rw [← mul_assoc,Connection.sign_mul,one_mul]

/-- The independent lowered entries of the raised matrices are the given ones. -/
theorem raised_entry (a : Fin 3 × Pair) (p : M) :
    lower ((raised hV).B a.1 p) a.2.val.1 a.2.val.2 = V a p := by
  rw [raised_lower,Slab.skew,dif_pos a.2.property]

end Raise

section Conjugate

variable (b : Bool) (P : Potential A₄ M)

/-- The potential `B_l^q = Q B_l Q`. -/
def signedPotential : Potential A₄ M where
  B l p := flip b * P.B l p * flip b
  smooth l α β := by
    simp_rw [flip_entry]
    exact (SmoothScalar.constant _).mul (P.smooth l α β)
  skew l p := flip_skew b (P.skew l p)

theorem signedPotential_entry (l : Fin 3) (p : M) (α β : Fin 4) :
    (signedPotential b P).B l p α β = frameSign b α * frameSign b β * P.B l p α β :=
  flip_entry b _ α β

/-- The conjugation by Q is its own inverse. -/
theorem signedPotential_twice : signedPotential b (signedPotential b P) = P := by
  obtain ⟨B,h₁,h₂⟩ := P
  have h : (fun l p => flip b * (flip b * B l p * flip b) * flip b) = B := by
    funext l p
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,flip_square,Matrix.one_mul,Matrix.mul_assoc,
      flip_square,Matrix.mul_one]
  simp only [signedPotential,h]

variable {g : BilinearField A₄ M} {t t' : M → ℝ} [IsManifold (𝓡∂ 4) ∞ M]
    {C : Setting A₄ g t} {C' : Setting A₄ g t'}

variable {P}

theorem signedPotential_phi (h : ∀ i : Fin 3, C'.e i.succ = C.e i.succ) (m l : Fin 3) (p : M) :
    (signedPotential b P).phi C' m l p = flip b * P.phi C m l p * flip b := by
  have H := flip_word b [C.e m.succ] (P.B l) p
  rw [← h m] at H
  rw [Potential.phi,Potential.phi,← h m]
  exact H

/-- The spatial frames of the two clocks agree, so `(curl B^q)_i = Q (curl B)_i Q`. -/
theorem signedPotential_curl (h : ∀ i : Fin 3, C'.e i.succ = C.e i.succ) (i : Fin 3) (p : M) :
    (signedPotential b P).curl C' i p = flip b * P.curl C i p * flip b := by
  simp only [Potential.curl,signedPotential_phi b h,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]

end Conjugate

end Curvature.LowReference.Export
