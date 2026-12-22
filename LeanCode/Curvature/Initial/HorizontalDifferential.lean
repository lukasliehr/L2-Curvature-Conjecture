import Curvature.Initial.HorizontalTensor.Slots
import Curvature.Initial.HorizontalCalculus.Chart
import Curvature.Initial.RotationCharts.Basic

/-!
# Differentiating smooth differences on a closed leaf

For the completed graph in (P3)(vii) use the Cartesian slot
formula at the actual orthonormal directions. The derivative
columns are continuous in the horizontal variables, including
when the selected leaf is an end leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDifferential
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open HorizontalTensor (slot_formula slots frame_apply frameCoord directional connection connection_entry)
open HorizontalCalculus (smooth_pull)

variable {u v : ComplexField r t}

theorem smooth_sub (_h : LeafData C ε d g F w s) (hu : SmoothRow F w s u) (hv : SmoothRow F w s v) :
    SmoothRow F w s (u - v) := by
  intro i x hx
  obtain ⟨O,a,ho,ha,sa,ea⟩ := hu i x hx
  obtain ⟨V,b,hv',hb,sb,eb⟩ := hv i x hx
  refine ⟨O ∩ V,a-b,ho.inter hv',⟨ha,hb⟩,
    (sa.mono inter_subset_left).sub (sb.mono inter_subset_right),?_⟩
  intro y hy
  exact congrArg₂ (· - ·) (ea ⟨hy.1.1,hy.2⟩) (eb ⟨hy.1.2,hy.2⟩)

include h

theorem formula (hu : SmoothRow F w s u) (y : Plane) (i : Fin 2) (I : Slot r t) :
    derivativeColumns F g w u i I (F.X w (s,y)) =
      fderiv ℝ (pull F w s (u I)) y (frameCoord g F w s y i) +
        slots (connection g (F.X w (s,y)) (F.push w s y (frameCoord g F w s y i)))
          (fun J => pull F w s (u J) y) I := by
  change directional F g w u (F.X w (s,y)) I (F.leafFrame g w (F.X w (s,y)) i) = _
  rw [frame_apply h,slot_formula hu h.time]

theorem sub (hu : SmoothRow F w s u) (hv : SmoothRow F w s v) :
    ∀ y i I, derivativeColumns F g w (u - v) i I (F.X w (s,y)) =
      (derivativeColumns F g w u - derivativeColumns F g w v) i I (F.X w (s,y)) := by
  intro y i I
  change _ = derivativeColumns F g w u i I (F.X w (s,y)) -
    derivativeColumns F g w v i I (F.X w (s,y))
  have he (J : Slot r t) : pull F w s ((u-v) J) = pull F w s (u J) - pull F w s (v J) := rfl
  rw [formula h (smooth_sub h hu hv),formula h hu,formula h hv,he,
    fderiv_sub ((smooth_pull h (hu I)).differentiable (by simp) _)
      ((smooth_pull h (hv I)).differentiable (by simp) _)]
  simp only [sub_apply,slots,pull,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

theorem coord_continuous (i : Fin 2) : Continuous (fun y => frameCoord g F w s y i) := by
  have hm : ContDiff ℝ (∞:ℕ∞ω) (fun y => (F.gamma g w s y)⁻¹) :=
    (RotationCharts.matrixOf 2).contDiff.comp
      (contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => (h.inverse j k).1)
  have hp (y : Plane) (_ : y ∈ univ) : ((F.gamma g w s y)⁻¹).PosDef :=
    (EntireGraph.induced_pos (F.orthogonal w) h.metric _ _).inv
  have hr : ContDiff ℝ (∞:ℕ∞ω) (fun y => Phase.orthogonalizer (F.gamma g w s y)) :=
    contDiffOn_univ.mp (Alignment.MatrixRoots.field_smooth hm.contDiffOn hp).1
  apply ContDiff.continuous (n := (∞:ℕ∞ω)) (𝕜 := ℝ)
  apply (contDiff_piLp 2).mpr
  intro j
  change ContDiff ℝ (∞:ℕ∞ω) (fun y => ∑ l, Phase.orthogonalizer (F.gamma g w s y) j l * axis i l)
  exact ContDiff.sum fun l _ =>
    ((RicciCoordinates.coord j l).contDiff.comp hr).mul contDiff_const

theorem continuous (hu : SmoothRow F w s u) (i : Fin 2) (I : Slot r t) :
    Continuous (pull F w s (derivativeColumns F g w u i I)) := by
  have hv := coord_continuous h i
  have hp : Continuous (F.push w s) := (F.chart w h.time).1.continuous_fderiv (by simp)
  have hc := (contDiffOn_univ.mp (HorizontalTensor.metric_data h).patch.chart.smooth_christoffel).continuous
  have hg (j k : Fin 3) : Continuous (fun y =>
      (connection g (F.X w (s,y)) (F.push w s y (frameCoord g F w s y i)) j k : ℂ)) := by
    simp only [connection_entry]
    exact Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (((hc.comp (F.chart w h.time).1.continuous).clm_apply
        (hp.clm_apply hv)).clm_apply continuous_const))
  unfold pull
  simp only [formula h hu,slots]
  exact (((smooth_pull h (hu I)).continuous_fderiv (by simp)).clm_apply hv).add
    ((continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      (hg _ _).mul (smooth_pull h (hu _)).continuous).sub
        (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          (hg _ _).mul (smooth_pull h (hu _)).continuous))

theorem measurable (hu : SmoothRow F w s u) (i : Fin 2) :
    MeasurableRow F w s (derivativeColumns F g w u i) :=
  fun I => (continuous h hu i I).aestronglyMeasurable

end Curvature.Initial.HorizontalDifferential
