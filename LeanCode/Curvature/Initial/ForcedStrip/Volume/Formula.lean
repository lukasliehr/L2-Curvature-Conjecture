import Curvature.Initial.ForcedStrip.Volume.Chart

/-!
# Measurable integration over each geometric leaf

Lemma `st:fm062-1:strip-volume`. Tonelli applies on the Cartesian
product, and the leaf chart transports the area integral to its
actual surface in the fixed ambient space. The inner function is
Borel on the full closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Volume
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box dV)
open Norms (timeMeasure)

def leafIntegral (F : Phase) (g : Field) (w : Sphere) (u : Ambient → ℝ≥0∞) (s : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (F.a g w x) * u x ∂F.area g w s

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase}
    (h : Datum T CL ε g k F) (w : Sphere) {s : ℝ} {u : Ambient → ℝ≥0∞}

theorem parameter_integral {V : Label → ℝ≥0∞}
    (hv : Measurable (fun z : times 2 × Plane => V (z.1,z.2))) :
    Measurable (fun s : times 2 => ∫⁻ y, V (s,y)) :=
  hv.lintegral_prod_right'

theorem pull_measurable (F : Phase) (w : Sphere) (hu : Measurable u) :
    Measurable (fun z : times 2 × Plane => u (F.X w (z.1,z.2))) :=
  hu.comp ((F.smooth_X w).continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨z.1.property,trivial⟩)).measurable

include h

theorem leaf_eq (hs : s ∈ times 2) (hu : Measurable u) :
    leafIntegral F g w u s =
      ∫⁻ y, ENNReal.ofReal (jac F g w (s,y)) * u (F.X w (s,y)) := by
  have hm := (Parabolic.Graph.slice_continuous (lapse_chart h w) hs).measurable.ennreal_ofReal
  have hf := hu.comp (F.chart w hs).1.continuous.measurable
  have hr := (Norms.density_smooth h.ambient F w hs).1.continuous.measurable.ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (F.a g w x) * u x ∂(F.chartArea g w s).map
    (fun y => F.X w (s,y))) = _
  rw [(chart_embedding w F hs).lintegral_map]
  refine (lintegral_withDensity_eq_lintegral_mul _ hr (hm.mul hf)).trans ?_
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply,Function.comp_apply,jac,ENNReal.ofReal_mul
    (lapse_pos h w (s,y) ⟨hs,trivial⟩).le]
  ring

theorem leaf_measurable (hu : Measurable u) :
    Measurable (fun s : times 2 => leafIntegral F g w u s) := by
  have hd : Continuous (fun z : times 2 × Plane => jac F g w (z.1,z.2)) :=
    (jac_continuous h w).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,trivial⟩)
  have he : (fun s : times 2 => leafIntegral F g w u s) =
      fun s => ∫⁻ y, ENNReal.ofReal (jac F g w (s.val,y)) * u (F.X w (s.val,y)) :=
    funext fun s => leaf_eq h w s.property hu
  rw [he]
  exact (hd.measurable.ennreal_ofReal.mul (pull_measurable F w hu)).lintegral_prod_right'

theorem integrate (hu : Measurable u) :
    (∫⁻ x in F.S w, u x ∂dV g) = ∫⁻ s, leafIntegral F g w u s ∂timeMeasure := by
  have hd := ((jac_continuous h w).aemeasurable (μ := volume)
    (GraphMeasures.measurable_box 2)).ennreal_ofReal
  have hm := (F.smooth_X w).continuousOn.aemeasurable (μ := volume) (GraphMeasures.measurable_box 2)
  have he : AEMeasurable (fun z => ENNReal.ofReal (jac F g w z) * u (F.X w z))
      (timeMeasure.prod (volume : Measure Plane)) := by
    rw [← product]
    exact hd.mul (hu.comp_aemeasurable hm)
  rw [formula h w u hu,product,lintegral_prod _ he]
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
    (leaf_eq h w hs hu).symm)

end Curvature.Initial.ForcedStrip.Volume
