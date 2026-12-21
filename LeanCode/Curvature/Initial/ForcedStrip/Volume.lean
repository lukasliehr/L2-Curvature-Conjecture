import Curvature.Initial.ForcedStrip.Volume.Square

/-!
# Strip volume and the measure on each leaf

Lemma `st:fm062-1:strip-volume`. The theorem `strip_volume` treats
nonnegative Borel functions on the strip. Almost-everywhere agreement
on the strip implies agreement in almost every leaf by `slice_ae`.
Thus the norm comparison applies to arbitrary second-power classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Volume
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Norms (timeMeasure timeLp stripLp mixedLp)

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase}
    (h : Datum T CL ε g k F) (w : Sphere)
    {E : Type*} [NormedAddCommGroup E] {u v : Ambient → E}

include h

theorem surface_ae {A : Type*} {f₁ f₂ : Ambient → A}
    (he : f₁ =ᵐ[(dV g).restrict (F.S w)] f₂) :
    ∀ᵐ s ∂timeMeasure, f₁ =ᵐ[F.area g w s] f₂ := by
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    slice_ae h w he] with s hs he'
  exact ((chart_embedding w F hs).ae_map_iff (p := fun x => f₁ x = f₂ x)).mpr he'

theorem surface_measurable (hu : AEStronglyMeasurable u ((dV g).restrict (F.S w))) :
    ∀ᵐ s ∂timeMeasure, AEStronglyMeasurable u (F.area g w s) :=
  (surface_ae h w hu.ae_eq_mk).mono fun _ he =>
    hu.stronglyMeasurable_mk.aestronglyMeasurable.congr he.symm

theorem trace_congr (he : u =ᵐ[(dV g).restrict (F.S w)] v) :
    trace F g w u =ᵐ[timeMeasure] trace F g w v :=
  (slice_ae h w he).mono fun _ hs => eLpNorm_congr_ae hs

theorem comparison (hsmall : CL * ε ≤ 1/2)
    (hu : AEStronglyMeasurable u ((dV g).restrict (F.S w))) :
    AEMeasurable (trace F g w u) timeMeasure ∧
    timeLp 2 (trace F g w u) ≤ ENNReal.ofReal (√2) * eLpNorm u 2 ((dV g).restrict (F.S w)) := by
  let v := hu.mk u
  have hm : Measurable (fun x => ‖v x‖ₑ ^ 2) := hu.stronglyMeasurable_mk.enorm.pow_const 2
  have he : u =ᵐ[(dV g).restrict (F.S w)] v := hu.ae_eq_mk
  have htr := trace_congr h w he
  have hm' : AEMeasurable (trace F g w v) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc (trace_measurable h w hm)
  have hu' := hm'.congr htr.symm
  refine ⟨hu',?_⟩
  rw [timeLp,if_pos hu',eLpNorm_congr_ae htr,eLpNorm_congr_ae he]
  exact strong h w hsmall hm

theorem mixed_le (hsmall : CL * ε ≤ 1/2) {f : Ambient → ℝ}
    (hf : MemLp f 2 ((dV g).restrict (F.S w))) :
    mixedLp F g w 2 2 f ≤ ENNReal.ofReal (√2) * stripLp F g w 2 f :=
  (comparison h w hsmall hf.1).2

theorem class_le (hsmall : CL * ε ≤ 1/2) (u : Lp E 2 ((dV g).restrict (F.S w))) :
    timeLp 2 (trace F g w ⇑u) ≤ ENNReal.ofReal (√2) * ‖u‖ₑ := by
  rw [Lp.enorm_def]
  exact (comparison h w hsmall (Lp.memLp u).1).2

end Curvature.Initial.ForcedStrip.Volume
