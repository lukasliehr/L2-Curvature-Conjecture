import Curvature.Initial.Annulus.Defects.Assembly
import Curvature.Initial.Annulus.Auxiliary

/-!
# Physical and auxiliary initial data in the same chart

Theorem 46.6 (`st:initial-defects:normalized-data:theorem`).
The physical constants depend only on the chosen annulus witness
and the order. The low constant is uniform over all cutoff inputs.
-/

noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (Choices Setup)

variable {c : Choices} {S : Setup c}

theorem normalized_data (p : Parameters S) :
    ∃ (C : ℝ) (T : ℕ → ℝ), 1 ≤ C ∧ (∀ w, 2 ≤ w → 0 < T w) ∧
      ∀ D : CutoffInput p, Defects.Conclusion D C T := by
  obtain ⟨CD,CH,L,_,hH,_,h⟩ := Auxiliary.auxiliary p
  exact ⟨Defects.constant p CD CH,Physical.constant p.W.T,Defects.constant_ge _ _ _,
    fun w hw => Physical.constant_pos (p.W.tame_pos w hw),fun D => Defects.assembly hH (h D)⟩

end Curvature.Initial.Annulus
