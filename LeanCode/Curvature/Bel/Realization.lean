import Curvature.Bel.Realization.Regular
import Curvature.Bel.Realization.Weighted
import Curvature.Bel.Realization.Null

/-!
# Open coordinate realization of a comparison cut

Lemma 19.42 (`st:fd021-1:realization`). The open domain and defining
functions are fixed by the cut data. The global extension of the
weighted current on the region's open chart is then restricted to
that domain. Both selected face measures see a null overlap.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

theorem realization {R : Region} (c : Restrictions R)
    {P : ChartPoint → ChartPoint →L[ℝ] ℝ} (hP : ChartSmooth R.O P) :
    ∃ A : OpenData c P, A.NullOverlaps := by
  obtain ⟨V,hV,hw,hd⟩ := R.weighted_extension hP
  let A : OpenData c P := {
    data := c.data
    contains := c.omega_sub
    selected := rfl
    cut := c.cut_eq
    agrees := fun i _ hx => c.agrees i hx.2
    V := V
    smooth := hV.mono c.U_W
    weighted := fun p hp => hw p (c.subset_O hp)
    divergence := fun p hp => hd p (c.subset_O hp)
  }
  exact ⟨A,A.null_overlaps⟩

end Curvature.Bel
