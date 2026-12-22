import Curvature.Optical.ShortNull.Surface.Isometry

/-!
# Half order norms in a surface chart

Lemma `st:short-null:half`. The class of a function on the surface and that of its pullback
determine each other, since the smooth positive density has the null sets of Lebesgue measure.
The two half norms are finite together and comparable with the constant of the chart, by
interpolation between the comparisons in L² and in the energy space.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.SurfaceChart
open Heat.Plane (X)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ N] {g : BilinearField I N} {P : Set N} {C : ℝ} (S : SurfaceChart I g P C)
    {𝕂 : Type*} [RCLike 𝕂]

/-- `C⁻¹‖v‖_{H^(1/2)(P)} ≤ ‖v ∘ ψ‖_{H^(1/2)(ℝ²)} ≤ C‖v‖_{H^(1/2)(P)}` for the extended norms. -/
theorem half_comparison (v : N → 𝕂) :
    ENNReal.ofReal C⁻¹ * S.half v ≤ flatHalf (v ∘ S.map) ∧
      flatHalf (v ∘ S.map) ≤ ENNReal.ofReal C * S.half v := by
  have hC : 0 < C := zero_lt_one.trans_le S.one_le
  refine ⟨?_,flatHalf_le S.plane _⟩
  calc ENNReal.ofReal C⁻¹ * S.half v
      ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * flatHalf (v ∘ S.map)) := by
        gcongr
        exact half_le S.plane _
    _ = flatHalf (v ∘ S.map) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le),inv_mul_cancel₀ hC.ne',
          ENNReal.ofReal_one,one_mul]

/-- The function belongs to `H^(1/2)(P)` exactly when its pullback belongs to `H^(1/2)(ℝ²)`. -/
theorem half_iff (v : N → 𝕂) : S.half v < ⊤ ↔ flatHalf (v ∘ S.map) < ⊤ :=
  half_lt_top_iff S.plane _

variable [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- Pullback of classes is well defined and injective, in L² and for all functions. -/
theorem comp_ae {G : Type*} {v w : N → G} :
    v =ᵐ[S.area] w ↔ v ∘ S.map =ᵐ[volume] w ∘ S.map := S.ae_area

theorem comp_memLp {v : N → 𝕂} : MemLp v 2 S.area ↔ MemLp (v ∘ S.map) 2 volume :=
  S.memLp_area.trans (ShortNull.memLp_area S.plane)

/-- The half norms of all representatives agree on both sides. -/
theorem half_class_congr {v w : N → 𝕂} (h : v =ᵐ[S.area] w) :
    S.half v = S.half w ∧ flatHalf (v ∘ S.map) = flatHalf (w ∘ S.map) :=
  ⟨S.half_congr h,flatHalf_congr (S.comp_ae.mp h)⟩

/-- Comparison of the Lebesgue norms on the surface and in the chart. -/
theorem eLpNorm_comparison {G : Type*} [NormedAddCommGroup G] (v : N → G) (p : ℝ≥0∞) :
    eLpNorm v p S.area ≤ ENNReal.ofReal (C ^ (p.toReal)⁻¹) * eLpNorm (v ∘ S.map) p volume ∧
      eLpNorm (v ∘ S.map) p volume ≤ ENNReal.ofReal (C ^ (p.toReal)⁻¹) * eLpNorm v p S.area := by
  rw [S.eLpNorm_area]
  exact ShortNull.eLpNorm_area S.plane _ p

end Curvature.Optical.ShortNull.SurfaceChart
