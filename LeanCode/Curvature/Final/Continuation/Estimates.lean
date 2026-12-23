import Curvature.Introduction.Assembly.Exact.Scalars
import Curvature.Introduction.Propagation
import Curvature.Main.Prefix

/-!
# The estimates on closed cuts at given common choices

Common to Proposition `st:a21-main:assembly` and Theorem `thm:given-development`. The time `T₀`, the
low constant `C` and the sequence of higher constants belong to a low record and a higher choice,
which are fixed before the datum. On every closed development of a datum over `[0,d]`, `0 < d ≤ T₀`,
the a priori bounds and the propagation of each intrinsic order hold with these constants. A single
positive order is estimated as soon as its own initial size is finite.

`exact_pair` is the last sentence of both main theorems. The real values of the order-zero size and
of the volume radius of one datum satisfy the two initial tests.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Final

open Main (LowRecord HigherChoice)
open Propagation (CutDevelopment)

universe u z a b

namespace Closed

variable {L : LowRecord.{u,0,0,z,a,b}} {D : MaximalData.{u}} (h : D.AsymptoticallyFlat)
    (hp : D.P 0 ≤ ENNReal.ofReal L.M) (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1)
    {d : ℝ} (hd : d ∈ Ioc 0 L.T₀) (P : CutDevelopment.{u,z} D d) (s : P.J)

include h hp hv hd

/-- The two low estimates on every closed development of the datum. -/
theorem low_estimates :
    P.dev.H s 0 + P.dev.space.secondDerivativeSize s ≤ ENNReal.ofReal L.C ∧
      ENNReal.ofReal L.C⁻¹ ≤ P.dev.radius s := by
  have hb := L.apriori P.dev h hp hv hd (.inl P.carrier) P.clock P.admissible s
  rw [P.dev.H_zero s]
  exact ⟨hb.combined,hb.noncollapse⟩

/-- The estimate of one positive order with a finite initial size. -/
theorem high_estimates (H : HigherChoice L) {m : ℕ} (hm : 1 ≤ m) (hi : D.P m < ⊤) :
    P.dev.H s m ≤ ENNReal.ofReal (H.A m) * D.P m :=
  (le_iSup (fun r => P.dev.H r m) s).trans
    (H.propagation P.dev h hp hv hd P.carrier P.clock P.admissible hm hi)

end Closed

/-- For a datum with finite order-zero size and positive volume radius one may take
`M = toReal P₀` and `ν = toReal v₀`. -/
theorem exact_pair (D : MaximalData.{u}) (h₀ : D.P 0 < ⊤) (hv : 0 < volumeRadius D.metric 1) :
    0 ≤ (D.P 0).toReal ∧ 0 < (volumeRadius D.metric 1).toReal ∧
      D.P 0 ≤ ENNReal.ofReal (D.P 0).toReal ∧
      ENNReal.ofReal (volumeRadius D.metric 1).toReal ≤ volumeRadius D.metric 1 := by
  obtain ⟨hM,hν,he,he'⟩ := D.exact_sizes h₀ hv
  exact ⟨hM,hν,he.ge,he'.le⟩

end Curvature.Final
