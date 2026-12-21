import Curvature.Bel.Cuts.FaceDensity.Metric
import Curvature.Bel.Cuts.Signed

/-!
# Restrict the weighted face measure to an arbitrary adapted chart

For `st:fd021-1:face-density` integrate first on the regular level
itself and then map into the ambient open set. Only continuity on
the actual parameter domain is used. The result also describes the
zero measure when the parameter domain is empty.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Cuts.Level.Param

open Sobolev (Domain)
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {L : Level n V} (C : L.Param)

theorem lintegral_level (p : L.Z) {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in C.e.target, f x ∂L.σ) =
      ∫⁻ y in C.Y, ENNReal.ofReal (C.density y) * f (C.X y) := by
  let χ := C.chart p
  let A := MetricCoordinates.fromAtlas (L.chart_mem C p)
  rw [σ,Measure.restrict_map measurable_subtype_coe C.e.open_target.measurableSet,
    lintegral_map hf measurable_subtype_coe]
  have hm : Measurable (fun x : L.Z => f x.val) := hf.comp measurable_subtype_coe
  refine (L.weighted_integral A hm).trans ?_
  apply setLIntegral_congr_fun C.openY.measurableSet
  intro y hy
  have he : (A.toFun y).val = C.X y := C.lift_apply p hy
  have hd : A.density (basis n) L.metric y = Real.sqrt (C.gram y).det :=
    (Coarea.density_formula (basis n) L.riemannian (L.chart_mem C p) hy).trans
      (congrArg (fun G : Matrix (Fin n) (Fin n) ℝ => Real.sqrt G.det) (C.gram_eq p hy))
  change ENNReal.ofReal (L.factor (A.toFun y)) * f (A.toFun y).val *
    ENNReal.ofReal (A.density (basis n) L.metric y) = _
  dsimp only
  rw [hd,factor,he,C.density_formula hy,div_eq_mul_inv,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  ac_rfl

theorem sigma_restrict :
    L.σ.restrict C.e.target =
      Measure.map C.X ((volume.restrict C.Y).withDensity fun y => ENNReal.ofReal (C.density y)) := by
  have hm := C.X_smooth.continuousOn.aemeasurable (μ := volume) C.openY.measurableSet
  have hw := (C.density_continuous.aemeasurable (μ := volume) C.openY.measurableSet).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map' hf.aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hw (g := fun y => f (C.X y)) (hf.comp_aemeasurable hm)]
  by_cases hn : Nonempty L.Z
  · exact C.lintegral_level hn.some hf
  · letI he : IsEmpty L.Z := not_nonempty_iff.mp hn
    have hy : C.Y = ∅ := eq_empty_iff_forall_notMem.mpr fun y h =>
      he.false ⟨C.X y,C.X_level h⟩
    have hz : L.weighted = 0 := Subsingleton.elim _ _
    simp [σ,hy,hz]

theorem pullback_null {A : Set V} (hA : L.σ A = 0) : volume {y ∈ C.Y | C.X y ∈ A} = 0 := by
  have hm := C.X_smooth.continuousOn.aemeasurable (μ := volume) C.openY.measurableSet
  have hw := (C.density_continuous.aemeasurable (μ := volume) C.openY.measurableSet).ennreal_ofReal
  have ha : volume.restrict C.Y ≪
      (volume.restrict C.Y).withDensity (fun y => ENNReal.ofReal (C.density y)) :=
    withDensity_absolutelyContinuous' hw ((ae_restrict_mem C.openY.measurableSet).mono
      fun _ hy => (ENNReal.ofReal_pos.mpr (C.density_pos hy)).ne')
  have hz : L.σ.restrict C.e.target A = 0 :=
    (Measure.restrict_le_self A).trans_eq hA |>.antisymm bot_le
  rw [C.sigma_restrict] at hz
  have hh := ha (Measure.preimage_null_of_map_null
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hz)
  rw [Measure.restrict_apply' C.openY.measurableSet,inter_comm] at hh
  exact hh

theorem integral_chart {f : V → ℝ} (hf : IntegrableOn f C.e.target L.σ) :
    IntegrableOn (fun y => C.density y * f (C.X y)) C.Y volume ∧
      (∫ x in C.e.target, f x ∂L.σ) = ∫ y in C.Y, C.density y * f (C.X y) := by
  rw [IntegrableOn,C.sigma_restrict] at hf
  rw [C.sigma_restrict]
  exact signed_density_ae (C.X_smooth.continuousOn.aemeasurable (μ := volume) C.openY.measurableSet)
    (C.density_continuous.aemeasurable (μ := volume) C.openY.measurableSet)
    ((ae_restrict_mem C.openY.measurableSet).mono fun _ hy => (C.density_pos hy).le) hf

end Curvature.Bel.Cuts.Level.Param
