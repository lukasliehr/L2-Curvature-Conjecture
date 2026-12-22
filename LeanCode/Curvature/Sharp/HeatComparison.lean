import Curvature.Sharp.HeatComparison.Core
import Curvature.Sharp.Bands

/-!
# Heat and Euclidean blocks in three time norms

Corollary `st:sharp-b:heat-comparison`. The mixed norms use the
completed time measure and the zero convention on bad slices of a
joint version. The literal comparison in `HeatComparison.literal`
uses every prescribed slice, including any exceptional time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.HeatComparison

open Frame (Leaf)
open Heat (Profiles)
open Heat.Parameter (Time completed)
open Interface (dt)
open Bands (a d)

variable {T K : ℝ} {r : ℕ} (p : Profiles) (C : Cutoff)
    {L : Time T → Leaf K} {q : ℝ≥0∞}

/-- No endpoint or product null set is removed in defining the integrand.
Taking the essential supremum is part of the outer norm at q = ∞. -/
def timeNorm (q : ℝ≥0∞) (v : Time T → ℝ≥0∞) :=
  eLpNorm (α := NullMeasurableSpace (Time T) (dt T)) v q (dt T).completion

theorem timeNorm_eq {v : Time T → ℝ≥0∞} (hv : Measurable[completed T,_] v) :
    timeNorm q v = eLpNorm v q (dt T) := by
  have hm : NullMeasurable v (dt T) := hv
  exact eLpNorm_comp_measurePreserving hm.aemeasurable.aestronglyMeasurable
    (measurePreserving_from_completion (dt T))

theorem time_preserves (hq : 1 ≤ q) :
    Preserves (fun f : Time T → ℝ≥0∞ => Measurable[completed T,_] f) (timeNorm q) :=
  mixed_preserves (I := NullMeasurableSpace (Time T) (dt T)) (dt T).completion hq

def mixedHeat (q : ℝ≥0∞) (L : Time T → Leaf K) (u : ∀ t, (L t).Pivot r) :=
  ∑' j, timeNorm q (fun t => a (L t) p (u t) j)

def mixedFourier (q : ℝ≥0∞) (L : Time T → Leaf K) (u : ∀ t, (L t).Pivot r) :=
  ∑' j, timeNorm q (fun t => d (L t) C (u t) j)

theorem mixed (hT : T ∈ Ioc 0 1) (h : Bands.Joint L) (hL : ∀ t, (L t).density)
    (hq : 1 ≤ q) (u : ∀ t, (L t).Pivot r)
    (hu : StronglyMeasurable[completed T] (fun t => (L t).read r (u t))) :
    (ENNReal.ofReal (cost K r p))⁻¹ * mixedHeat p q L u ≤ mixedFourier C q L u ∧
    mixedFourier C q L u ≤ ENNReal.ofReal (cost K r p) * mixedHeat p q L u :=
  compare p C hL u (time_preserves hq) (Bands.measurable_masses hT h C p hu)

theorem fields {m n : ℕ} (hT : T ∈ Ioc 0 1) (h : Bands.Joint L) (hL : ∀ t, (L t).density)
    (hq : 1 ≤ q) {F : Interface.Field T m n} (hF : Interface.Lebesgue F) :
    let u := Interface.input L (Interface.version F hF)
    (ENNReal.ofReal (cost K (m+n) p))⁻¹ * mixedHeat p q L u ≤ mixedFourier C q L u ∧
    mixedFourier C q L u ≤ ENNReal.ofReal (cost K (m+n) p) * mixedHeat p q L u :=
  compare p C hL (Interface.input L (Interface.version F hF)) (time_preserves hq)
    (Bands.field_masses hT h C p hF)

end Curvature.Sharp.HeatComparison
