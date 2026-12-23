import Curvature.Introduction.Size
import Curvature.Introduction.VolumeRadius
import Curvature.Introduction.End

/-!
# Initial bounds for the assembly

Definition 137.51 (`st:fd208-2:data`). A datum at `(m,ν)` is a labelled
maximal vacuum datum together with one end chart that carries both
weighted fields. The two quantitative bounds use the extended sizes.
Every intrinsic order is finite, with no quantitative bound beyond
order zero.
-/

open scoped ENNReal
noncomputable section

namespace Curvature

universe u

/-- A datum at the real bounds `m ≥ 0` and `ν > 0`. The end chart is
part of the record. -/
structure BoundedDatum (m ν : ℝ) where
  data : MaximalData.{u}
  nonnegative : 0 ≤ m
  positive : 0 < ν
  chart : EndChart data.M
  decays : data.Decays chart
  curvature : data.P 0 ≤ ENNReal.ofReal m
  volume : ENNReal.ofReal ν ≤ volumeRadius data.metric 1
  finite : ∀ j, data.P j < ⊤

namespace BoundedDatum

variable {m ν : ℝ}

theorem asymptoticallyFlat (B : BoundedDatum.{u} m ν) : B.data.AsymptoticallyFlat :=
  ⟨B.chart,B.decays⟩

/-- The labelled data at `(m,ν)` are exactly the asymptotically flat
maximal vacuum data with the displayed bounds. The labelled datum is
unchanged when an end chart is selected. -/
theorem exists_iff (D : MaximalData.{u}) :
    (∃ B : BoundedDatum.{u} m ν, B.data = D) ↔
      0 ≤ m ∧ 0 < ν ∧ D.AsymptoticallyFlat ∧ D.P 0 ≤ ENNReal.ofReal m ∧
        ENNReal.ofReal ν ≤ volumeRadius D.metric 1 ∧ ∀ j, D.P j < ⊤ := by
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨B.nonnegative,B.positive,B.asymptoticallyFlat,B.curvature,B.volume,B.finite⟩
  · rintro ⟨hm,hν,⟨c,hc⟩,hp,hv,hf⟩
    exact ⟨⟨D,hm,hν,c,hc,hp,hv,hf⟩,rfl⟩

end BoundedDatum
end Curvature
