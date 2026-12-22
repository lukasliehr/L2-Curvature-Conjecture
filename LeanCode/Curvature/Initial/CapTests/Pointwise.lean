import Curvature.Initial.StructuredSymbol
import Curvature.Initial.TangentialAdjoints.Density

/-!
# Continuous representatives of cap data

Lemma `st:fd084-2:pointwise`. Strict positivity of the metric
density transfers the almost-everywhere bound to Lebesgue measure.
Truncate at this bound and use full support of Lebesgue measure.
For a symbol, retain the sum of the background and remainder sizes
when passing to the pointwise estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial
open Angular (Sphere Space)
open DiagonalCaps (Geometry)

namespace CapTests

theorem volume_ac (G : Geometry) : volume ≪ G.volumeG := by
  rw [G.volume_eq,Continuity.dV]
  have hc : Continuous G.metric.J :=
    continuousOn_univ.mp G.metric.J_regular.continuousOn
  exact withDensity_absolutelyContinuous' hc.aemeasurable.ennreal_ofReal
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (G.metric.J_pos (mem_univ x))).ne')

theorem pointwise {E : Type*} [LinearOrder E] [TopologicalSpace E] [OrderTopology E]
    {v : Space → E} {C : E} (hv : Continuous v) (ha : ∀ᵐ x ∂volume, v x ≤ C) (x : Space) :
    v x ≤ C := by
  have he : v =ᵐ[volume] fun y => min (v y) C := ha.mono fun _ hy => (min_eq_left hy).symm
  exact min_eq_left_iff.mp
    (congrFun (Measure.eq_of_ae_eq he hv (hv.inf continuous_const)) x).symm

theorem pointwise_metric (G : Geometry) {v : Space → ℝ} {C : ℝ} (hv : Continuous v)
    (ha : ∀ᵐ x ∂G.volumeG, v x ≤ C) (x : Space) : v x ≤ C :=
  pointwise hv ((volume_ac G).ae_le ha) x

theorem enorm_le (G : Geometry) {E : Type*} [NormedAddCommGroup E] {v : Space → E}
    (hv : Continuous v) (x : Space) : ‖v x‖ₑ ≤ eLpNorm v ⊤ G.volumeG := by
  apply pointwise hv.enorm _ x
  apply (volume_ac G).ae_le
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  exact ENNReal.ae_le_essSup _

theorem norm_le (G : Geometry) {E : Type*} [NormedAddCommGroup E] {v : Space → E}
    {C : ℝ} (hc : 0 ≤ C) (hv : Continuous v) (ha : eLpNorm v ⊤ G.volumeG ≤ ENNReal.ofReal C)
    (x : Space) : ‖v x‖ ≤ C := by
  have he := (enorm_le G hv x).trans ha
  rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hc] at he

end CapTests

namespace StructuredSymbol.S1
variable {G : Geometry} {b : Symbol G.R₀} {D : ℝ}

theorem remainder (G : Geometry) (b : Symbol G.R₀) (w : Sphere) (x : Space) :
    ‖b.remainder (x,w)‖ₑ ≤ eLpNorm (b.r w) ⊤ G.volumeG :=
  CapTests.enorm_le G (b.spatial w).continuous x

theorem pointwise (h : S1 G b D) (hd : 0 ≤ D) (w : Sphere) (x : Space) :
    ‖b.background w‖ + ‖b.remainder (x,w)‖ ≤ D := by
  apply (ENNReal.ofReal_le_ofReal_iff hd).mp
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm]
  exact (add_le_add le_rfl (remainder G b w x)).trans (h.lower w)

theorem value_le (h : S1 G b D) (hd : 0 ≤ D) (z : Space × Sphere) :
    ‖b.value z‖ ≤ D :=
  (norm_add_le _ _).trans (h.pointwise hd z.2 z.1)

theorem bounded (h : S1 G b D) (hd : 0 ≤ D) : Bounds.Bounded b.value :=
  ⟨b.value_regular.continuous.measurable,D,hd,h.value_le hd⟩

end StructuredSymbol.S1
end Curvature.Initial
