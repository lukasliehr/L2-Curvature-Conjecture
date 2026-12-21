import Curvature.Wave.SupportBound.Derivative
import Curvature.Wave.SupportBound.Family
import Curvature.Wave.SupportBound.Integration
import Curvature.Wave.Commuted

/-!
# Bounds for the differentiated Euclidean equation

Lemma 18.25 (`st:a3-linear-wave:support-independent`). The finite
square sums of physical derivatives compare to the Fourier norm.
The fixed-time estimate for the actual commuted right-hand side and
the scalar integration estimate use the same coefficient bound Mₛ.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Wave
open Sobolev
open Multipliers (partialSlot)

variable {d q s : ℕ} {S : System d q} {T lam Λ t : ℝ}

namespace SupportBound

theorem derivative_norms (u : H d q s) :
    familyNorm (indices d s) (fun α => partialSlot s α u) ≤ ‖u‖ ∧
      ‖u‖ ≤ Multipliers.D d s * familyNorm (indices d s) (fun α => partialSlot s α u) := by
  obtain ⟨hl,hu⟩ := Multipliers.partialSlot_bounds u
  constructor
  · exact le_of_sq_le_sq (by rw [familyNorm_sq]; exact hl) (norm_nonneg u)
  · apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans (Multipliers.one_le_D _ _))
      (familyNorm_nonneg _ _))
    rw [mul_pow,familyNorm_sq]
    exact hu

end SupportBound

namespace System.Bounded

variable (h : S.Bounded T lam Λ) {P : Cutoff} {U : H d q ↑(s+1:ℕ)} {V F : H d q s}

theorem commuted_force_bound (hs : 1 ≤ s) (ht : t ∈ Icc 0 T) (he : h.solves P s t U V F) :
    familyNorm (indices d s) (fun α => partialSlot s α F + h.commutator P s t U V α) ≤
      SupportBound.a d s lam (S.M T s) * ‖F‖ +
      SupportBound.b d s lam (S.M T s) * ‖lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U‖ :=
  SupportBound.family_bound h.positive (h.M_nonneg s) (norm_nonneg _) (norm_nonneg _)
    (SupportBound.time_derivative h hs ht P ((h.solves_iff _ _ _ _ _ _).mp he))
    (SupportBound.derivative_norms F).1 (fun _ ha => h.commutator_bound P U V ht ha)
    (fun _ _ => rfl)

end System.Bounded
end Curvature.Wave
