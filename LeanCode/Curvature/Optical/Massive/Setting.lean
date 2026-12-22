import Curvature.Optical.Massive.Setting.Basic
import Curvature.Optical.Hodge.Analysis.Energy
import Curvature.Optical.CutTrace.Setting
import Curvature.Sharp.Frame.Density.Leaf

/-!
# Optical faces with massive Hodge bounds

Definition 76.6 (`st:a16-massive:setting`). Each section is the given
geometric plane with the prescribed transported frame. The curvature
bulk term uses area. The other three energies use the Hodge weak
derivatives and the area cap graph. No smallness is imposed here.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X slab)
open Heat.Parameter (Time)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η s : ℝ} (H : Hodge.Setting s E M)

def atTime (t : Time s) : Plane where
  g x := H.γ (t,x)
  smooth := contDiffOn_univ.mp (H.γ_smooth.comp (f := fun x => (t.val,x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨t.property,hx⟩)
  metric := H.γ_metric t.property
  e := H.e t
  regular := H.axis_regular t.property
  ortho := H.parallel.ortho _ t.property
  oriented := H.positive _ t.property

theorem atTime_gram (t : Time s) (x : X) : (atTime H t).matrix x = H.gram (t,x) := by
  ext i j
  rw [H.gram_apply]
  simp [Plane.matrix,atTime,Sharp.Frame.basis,Sobolev.axis]

theorem atTime_J (t : Time s) (x : X) : (atTime H t).J x = H.J (t,x) := by
  rw [Plane.J,atTime_gram]
  rfl

theorem atTime_area (t : Time s) : (atTime H t).area = H.area t :=
  congrArg (Measure.withDensity volume) (funext fun x => congrArg ENNReal.ofReal (atTime_J H t x))

theorem atTime_weighted (t : Time s) (x : X) :
    (atTime H t).weightedGauss x = CutTrace.weightedGauss H (t,x) := by
  rw [Plane.weightedGauss,atTime_J]
  rfl

theorem atTime_rotation (t : Time s) (x v : X) :
    (atTime H t).rotation x v = H.Γ (t,x) v := rfl

def faceEnergy :=
  eLpNorm (CutTrace.gauss H) 2 (CutTrace.areaSlab H) +
    H.energy (H.list H.χ) + H.energy (H.list H.zeta) + H.energy (H.list H.kappaBar)

structure Face (C₀ h η s : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    extends Hodge.Setting s E M where
  slices : ∀ t, (atTime toSetting t).Bounds C₀ h η
  lapse : ∀ z ∈ ClosedData.cylinder 0 s X, C₀⁻¹ ≤ toSetting.n z ∧ toSetting.n z ≤ C₀
  differential : toSetting.leafSup 2 (toSetting.list (Hodge.Geometry.dP toSetting.n)) ≤
    ENNReal.ofReal (C₀*η)
  energy_bound : faceEnergy toSetting ≤ ENNReal.ofReal (C₀*η)

theorem lapse_range (hC : 2 ≤ C₀) {n : ℝ} (hn : n ∈ Icc (1/2:ℝ) 1) :
    C₀⁻¹ ≤ n ∧ n ≤ C₀ := by
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hC
  rw [one_div] at hh
  exact ⟨hh.trans hn.1,hn.2.trans (by linarith)⟩

namespace Face

variable (D : Face C₀ h η s E M)

include D in
theorem one : 1 ≤ C₀ := (D.slices ⟨0,left_mem_Icc.mpr D.time.1.le⟩).one

def slice (t : Time s) : Slice C₀ h η := ⟨atTime D.toSetting t,D.slices t⟩

def family (hc : h + η ≤ (2*C₀)⁻¹) : Family C₀ h η s where
  time := D.time
  slice t := ⟨D.slice t,hc⟩
  g := D.γ
  e := D.e
  metric := D.γ_smooth
  smooth := D.parallel.smooth
  g_eq _ _ := rfl
  e_eq _ := rfl

def areaMeasure := CutTrace.areaSlab D.toSetting
def lapseMeasure := Sharp.Frame.densityMeasure D.areaMeasure D.n

theorem bulk_equivalence {V : Type*} [NormedAddCommGroup V] (f : ℝ × X → V) (p : ℝ≥0∞) :
    eLpNorm f p D.lapseMeasure ≤ ENNReal.ofReal (C₀ ^ (1 / p.toReal)) *
      eLpNorm f p D.areaMeasure ∧
    eLpNorm f p D.areaMeasure ≤ ENNReal.ofReal (C₀ ^ (1 / p.toReal)) *
      eLpNorm f p D.lapseMeasure := by
  have he : ∀ᵐ z ∂slab s, C₀⁻¹ ≤ D.n z ∧ D.n z ≤ C₀ := by
    rw [Sharp.slab_closed]
    exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
      (fun z hz => D.lapse z hz)
  exact Sharp.Frame.norm_bounds (zero_lt_one.trans_le D.one)
    (ρ := D.n) (μ := D.areaMeasure) ((withDensity_absolutelyContinuous _ _).ae_le he) f p

end Face
end Curvature.Optical.Massive
