import Curvature.Optical.Cylinder.Laws
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# The full ambient derivative along the cylinder

For `st:first-optical:cylinder` keep the ambient derivative of a section
before its projection to the slice. It is torsion free on coordinate
fields and agrees with the Levi-Civita derivative of an ambient field.
All derivatives stay within the closed slab.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Cylinder

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}

namespace Data

open Transported Coarea

variable (A : Data I g t u s u₀) {z : Base} {F G : A.Section}

local notation "D" => domain s
local notation "R" => A.metric.toSmoothMetric.representative
local notation "C" => 𝓘(ℝ,Base)

set_option backward.isDefEq.respectTransparency false

def full (F : A.Section) (z X : Base) : TangentSpace I (A.Φ z) :=
  (chartD I (A.Φ z) (A.Φ z)).inverse (A.ambient F z X)

theorem full_map (F : A.Section) (z X : Base) :
    chartD I (A.Φ z) (A.Φ z) (A.full F z X) = A.ambient F z X :=
  (chartD_invertible I (mem_extChartAt_source _)).self_apply_inverse _

theorem nablaE_full (hz : z ∈ D) (F : A.Section) (X : Base) :
    A.nablaE F z X = A.project (A.Φ z) (A.full F z X) := A.nablaE_eq hz F X

theorem project_pair (p : M) (Y : TangentSpace I p) {W : TangentSpace I p}
    (hW : g p (A.T p) W = 0) : g p (A.project p Y) W = g p Y W := by
  rw [project,map_add,add_apply,map_smul,smul_apply,hW,smul_zero,add_zero]

theorem nablaE_pairing (hz : z ∈ D) (F : A.Section) (X : Base) {W : TangentSpace I (A.Φ z)}
    (hW : g (A.Φ z) (A.T (A.Φ z)) W = 0) :
    g (A.Φ z) (A.nablaE F z X) W = g (A.Φ z) (A.full F z X) W := by
  rw [A.nablaE_full hz,A.project_pair _ _ hW]

theorem components_congr (h : ∀ᶠ y in 𝓝[D] z, F y = G y) :
    A.components (A.Φ z) F =ᶠ[𝓝[D] z] A.components (A.Φ z) G := by
  filter_upwards [h] with y hy
  exact congrArg (chartD I (A.Φ z) (A.Φ y)) hy

theorem full_congr (hz : z ∈ D) (h : ∀ᶠ y in 𝓝[D] z, F y = G y) (X : Base) :
    A.full F z X = A.full G z X := by
  have he := A.components_congr h
  rw [full,full,ambient,ambient,Along.cov,Along.cov,he.fderivWithin_eq_of_mem hz,
    he.eq_of_nhdsWithin hz]

theorem full_linear (F : A.Section) (X V : Base) (c : ℝ) :
    A.full F z (c • X + V) = c • A.full F z X + A.full F z V := by
  have he : A.ambient F z (c • X + V) = c • A.ambient F z X + A.ambient F z V := by
    simp only [ambient,Along.cov,Along.tangent,map_add,map_smul,add_apply,smul_apply,smul_add]
    abel
  rw [full,he,map_add,map_smul]
  rfl

theorem full_smul (hz : z ∈ D) (hf : DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z)
    {c : Base → ℝ} (hc : DifferentiableWithinAt ℝ c D z) (X : Base) :
    A.full (fun y => c y • F y) z X =
      fderivWithin ℝ c D z X • F z + c z • A.full F z X := by
  have he : A.components (A.Φ z) (fun y => c y • F y) =
      c • A.components (A.Φ z) F := funext fun _ => map_smul _ _ _
  have hh : A.ambient (fun y => c y • F y) z X =
      fderivWithin ℝ c D z X • A.components (A.Φ z) F z + c z • A.ambient F z X := by
    rw [ambient,ambient,he,Along.cov,Along.cov,
      fderivWithin_smul (ClosedData.unique A.time.1 _ hz) hc hf]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      show (c • A.components (A.Φ z) F) z = c z • A.components (A.Φ z) F z from rfl,
      map_smul,smul_add]
    abel
  rw [full,hh,map_add,map_smul,map_smul,components,
    (chartD_invertible I (mem_extChartAt_source _)).inverse_apply_self]
  rfl

theorem full_add (hz : z ∈ D) (hf : DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z)
    (hg : DifferentiableWithinAt ℝ (A.components (A.Φ z) G) D z) (X : Base) :
    A.full (fun y => F y + G y) z X = A.full F z X + A.full G z X := by
  have he : A.components (A.Φ z) (fun y => F y + G y) =
      A.components (A.Φ z) F + A.components (A.Φ z) G := funext fun _ => map_add _ _ _
  rw [full,full,full,← map_add]
  congr 1
  rw [ambient,ambient,ambient,he,Along.cov,Along.cov,Along.cov,
    fderivWithin_add (ClosedData.unique A.time.1 _ hz) hf hg,add_apply,Pi.add_apply,map_add]
  abel

theorem pairing (hz : z ∈ D) (hf : DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z)
    (hg : DifferentiableWithinAt ℝ (A.components (A.Φ z) G) D z) (X : Base) :
    fderivWithin ℝ (fun y => g (A.Φ y) (F y) (G y)) D z X =
      g (A.Φ z) (A.full F z X) (G z) + g (A.Φ z) (F z) (A.full G z X) := by
  have he : (fun y => g (A.Φ y) (F y) (G y)) =ᶠ[𝓝[D] z] fun y =>
      R (A.Φ z) (A.patch (A.Φ z) y) (A.components (A.Φ z) F y)
        (A.components (A.Φ z) G y) := by
    filter_upwards [A.patch_pair hz] with y hy using (hy _ _).symm
  have hp := (A.patch_pair hz).self_of_nhdsWithin hz
  rw [he.fderivWithin_eq_of_mem hz,(A.along hz).pairing X hf hg,← hp,← hp,A.full_map,A.full_map]
  rfl

/-- The coordinate vector fields of the parametrization. -/
def pushed (V : Base) : A.Section := fun y => A.push y V

theorem pushed_components (hz : z ∈ D) (V : Base) :
    A.components (A.Φ z) (A.pushed V) =ᶠ[𝓝[D] z] Along.tangent D (A.patch (A.Φ z)) V := by
  have hs : ∀ᶠ y in 𝓝[D] z, A.Φ y ∈ (extChartAt I (A.Φ z)).source :=
    (A.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds (I := I) _)
  filter_upwards [self_mem_nhdsWithin,hs] with y hy ha
  exact (A.patch_deriv hy ha V).symm

theorem pushed_diff (hz : z ∈ D) (V : Base) :
    DifferentiableWithinAt ℝ (A.components (A.Φ z) (A.pushed V)) D z :=
  ((A.along hz).tangent_diff V).congr_of_eventuallyEq_of_mem (A.pushed_components hz V) hz

theorem torsion (hz : z ∈ D) (V W : Base) :
    A.full (A.pushed W) z V = A.full (A.pushed V) z W := by
  have h (V W : Base) : A.ambient (A.pushed W) z V =
      Along.cov D (A.patch (A.Φ z)) (Chart.christoffel (R (A.Φ z))) V
        (Along.tangent D (A.patch (A.Φ z)) W) z := by
    have he := A.pushed_components hz W
    rw [ambient,Along.cov,Along.cov,he.fderivWithin_eq_of_mem hz,he.eq_of_nhdsWithin hz]
  rw [full,full,h,h,(A.along hz).torsion]

/-- Restriction of an ambient vector field to the cylinder. -/
def restrict (_A : Data I g t u s u₀) (Y : ∀ p : M, TangentSpace I p) : _A.Section :=
  fun y => Y (_A.Φ y)

variable {Y : ∀ p : M, TangentSpace I p}

theorem restrict_components (hz : z ∈ D) {P : E → E} {U : Set E}
    (hY : VectorRepresentative I Y (A.Φ z) (A.Φ z) P U) :
    A.components (A.Φ z) (A.restrict Y) =ᶠ[𝓝[D] z] P ∘ A.patch (A.Φ z) := by
  have hs : ∀ᶠ y in 𝓝[D] z, A.Φ y ∈ (extChartAt I (A.Φ z)).source :=
    (A.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds (I := I) _)
  have hu := (A.along hz).df.continuousWithinAt.eventually (hY.isOpen.mem_nhds hY.mem)
  filter_upwards [hs,hu] with y hy hp
  exact (hY.eval hy hp).symm

theorem restrict_diff (hY : SmoothField I Y) (hz : z ∈ D) :
    DifferentiableWithinAt ℝ (A.components (A.Φ z) (A.restrict Y)) D z := by
  obtain ⟨P,U,hP⟩ := hY (A.Φ z) (A.Φ z) (mem_extChartAt_source _)
  have hd : DifferentiableAt ℝ P (A.patch (A.Φ z) z) :=
    (hP.smooth.contDiffAt (hP.isOpen.mem_nhds hP.mem)).differentiableAt (by simp)
  exact (hd.comp_differentiableWithinAt z (A.along hz).df).congr_of_eventuallyEq_of_mem
    (A.restrict_components hz hP) hz

theorem full_restrict (hY : SmoothField I Y) (hz : z ∈ D) (V : Base) :
    A.full (A.restrict Y) z V = A.metric.vectorDerivative Y (A.Φ z) (A.push z V) := by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  obtain ⟨P,W,hP⟩ := hY (A.Φ z) (A.Φ z) (mem_extChartAt_source _)
  have hd : DifferentiableAt ℝ P (A.patch (A.Φ z) z) :=
    (hP.smooth.contDiffAt (hP.isOpen.mem_nhds hP.mem)).differentiableAt (by simp)
  have he := A.restrict_components hz hP
  apply (chartD_invertible I (mem_extChartAt_source (A.Φ z))).injective
  rw [A.full_map,A.metric.toSmoothMetric.vectorDerivative_eval A.atlas hY hU hP,ambient,Along.cov,
    he.fderivWithin_eq_of_mem hz,he.eq_of_nhdsWithin hz,
    fderivWithin_comp_of_eq z hd.differentiableWithinAt (A.along hz).df (mapsTo_univ _ _)
      (ClosedData.unique A.time.1 _ hz) rfl,fderivWithin_univ,ContinuousLinearMap.comp_apply,
    show fderivWithin ℝ (A.patch (A.Φ z)) D z V = chartD I (A.Φ z) (A.Φ z) (A.push z V) from
      A.patch_deriv hz (mem_extChartAt_source _) V,
    A.patch_deriv hz (mem_extChartAt_source _) V]
  rfl

theorem T_smooth : SmoothField I (A.T) := A.metric.toSmoothMetric.smooth_normal A.clock A.timelike

theorem Tu_smooth : SmoothScalar I (fun p => mvfderiv I u p (A.T p)) :=
  smooth_directional A.metric.toSmoothMetric A.phase A.T_smooth

include A in
theorem N_smooth : SmoothField I (N I g t u) := by
  have hg : SmoothField I (sliceGradient I g t u) :=
    smooth_add_field (Coarea.smooth_gradient A.metric.toSmoothMetric A.phase)
      (smooth_smul_field A.Tu_smooth A.T_smooth)
  have hb : SmoothScalar I (b I g t u) :=
    smooth_inv_sqrt (smooth_metric_scalar A.metric.toSmoothMetric hg hg) fun p => by
      have hp := A.b_pos p
      simpa only [b,inv_pos,Real.sqrt_pos] using hp
  exact smooth_smul_field (smooth_neg_scalar hb) hg

include A in
theorem L_smooth : SmoothField I (L I g t u) := smooth_add_field A.T_smooth A.N_smooth

theorem n_smooth : ContDiffOn ℝ ∞ A.n D := by
  have h := (scalar_contMDiff (A.metric.toSmoothMetric.smooth_lapse A.clock A.timelike))
  exact contMDiffOn_iff_contDiffOn.mp (h.comp_contMDiffOn A.smooth)

end Data
end Curvature.Optical.Cylinder
