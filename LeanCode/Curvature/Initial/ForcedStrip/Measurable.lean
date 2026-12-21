import Curvature.Initial.ForcedStrip.Measurable.Slices
import Curvature.Initial.ForcedStrip.Calculus

/-!
# Horizontal norm measurability on each closed graph strip

Lemma 49.18 (`st:fb062-2:leaf-measurability`). Continuous scalar
and finite Cartesian component functions suffice. The mixed time
norms use the Lebesgue restriction to the closed interval. No
choice of a representative as a function of time is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Measurable
open Angular (Sphere)
open Parabolic.Graph (Label Ambient Plane)
open Continuity (box times)
open Norms (size timeMeasure leafH componentsH components)

theorem plane {G : times 2 × Plane → ℂ} (hG : Continuous G) (b : ℝ) :
    LowerSemicontinuous (fun s => size b (fun y => G (s,y))) ∧
    _root_.Measurable (fun s => size b (fun y => G (s,y))) :=
  ⟨lower hG b,borel hG b⟩

theorem slab {G : Label → ℂ} (hG : ContinuousOn G (box 2)) (b : ℝ) :
    LowerSemicontinuousOn (fun s => size b (fun y => G (s,y))) (times 2) := by
  have hc : Continuous (fun z : times 2 × Plane => G (z.1,z.2)) :=
    hG.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,trivial⟩)
  exact lowerSemicontinuous_restrict_iff.mp (lower hc b)

variable {F : Phase} {w : Sphere}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ambient → E}

omit [NormedSpace ℝ E] in
theorem continuous_pull (hu : ContinuousOn u (F.S w)) :
    ContinuousOn (u ∘ F.X w) (box 2) := by
  have hc := (F.pre w).graph_smooth.continuousOn.mono
    (Continuity.box_mono (F.pre w).le_cap)
  exact hu.comp ((euclideanOperator (F.Q w)).continuous.comp_continuousOn hc)
    (fun _ hz => mem_image_of_mem _ hz)

theorem regular_continuous {S : Set Ambient} (hu : Regular S u) : ContinuousOn u S := by
  intro x hx
  obtain ⟨V,v,ho,hV,hv,he⟩ := hu x hx
  have h : u =ᶠ[𝓝[S] x] v := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hV),self_mem_nhdsWithin]
      with y hy hS using (he ⟨hy,hS⟩).symm
  exact (hv.continuousOn.continuousAt (ho.mem_nhds hV)).continuousWithinAt.congr_of_eventuallyEq
    h (he ⟨hV,hx⟩).symm

theorem scalar {v : Ambient → ℝ} (hv : ContinuousOn v (F.S w)) (b : ℝ) :
    LowerSemicontinuous (fun s : times 2 => leafH F w s b v) := by
  have hc := Complex.continuous_ofReal.comp_continuousOn (continuous_pull hv)
  exact lowerSemicontinuous_restrict_iff.mpr (slab hc b)

theorem scalar_borel {v : Ambient → ℝ} (hv : Regular (F.S w) v) (b : ℝ) :
    _root_.Measurable (fun s : times 2 => leafH F w s b v) :=
  (scalar (regular_continuous hv) b).measurable

theorem scalar_ae {v : Ambient → ℝ} (hv : Regular (F.S w) v) (b : ℝ) :
    AEMeasurable (fun s => leafH F w s b v) timeMeasure :=
  aemeasurable_restrict_of_measurable_subtype measurableSet_Icc (scalar_borel hv b)

variable {r t : ℕ} {a : Ambient → AmbientTensor r t}

theorem tensor (ha : ContinuousOn a (F.S w)) (b : ℝ) :
    LowerSemicontinuous (fun s : times 2 => componentsH F w s b (components a)) := by
  refine lowerSemicontinuous_sum (f := fun i (s : times 2) => leafH F w s b (components a i))
    (fun i _ => scalar ?_ b)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn ha

theorem tensor_borel (ha : Regular (F.S w) a) (b : ℝ) :
    _root_.Measurable (fun s : times 2 => componentsH F w s b (components a)) :=
  (tensor (regular_continuous ha) b).measurable

theorem tensor_ae (ha : Regular (F.S w) a) (b : ℝ) :
    AEMeasurable (fun s => componentsH F w s b (components a)) timeMeasure :=
  aemeasurable_restrict_of_measurable_subtype measurableSet_Icc (tensor_borel ha b)

end Curvature.Initial.ForcedStrip.Measurable
