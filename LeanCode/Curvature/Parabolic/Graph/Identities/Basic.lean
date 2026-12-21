import Curvature.Parabolic.GraphSetting
import Curvature.Initial.ScalarImplicit

/-!
# Increasing smooth graph families on an open interval

For Lemma 20.16(b), the time and spatial regularity conditions
follow from ordinary smoothness in the open product. No extension
of the family through either end is required.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph
open Sobolev (Domain axis)

def speed (f : Label → ℝ) (w : Label) := deriv (fun s => f (s,w.2)) w.1

structure Rising (J : Set ℝ) (f : Label → ℝ) : Prop where
  open_set : IsOpen J
  interval : J.OrdConnected
  smooth : ContDiffOn ℝ ∞ f (strip J)
  positive : ∀ w ∈ strip J, 0 < speed f w

variable {J : Set ℝ} {f : Label → ℝ}

theorem spatial_regular_step (ho : IsOpen J) (hf : ContDiffOn ℝ ∞ f (strip J)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (spatial i f) (strip J) ∧
    ∀ w ∈ strip J, HasLineDerivAt ℝ (fun y => f (w.1,y)) (spatial i f w) w.2 (axis i) := by
  have hJ : IsOpen (strip J) := ho.prod isOpen_univ
  have hd (w : Label) (hw : w ∈ strip J) :
      HasLineDerivAt ℝ (fun y => f (w.1,y)) (fderiv ℝ f w (0,axis i)) w.2 (axis i) :=
    (((hf.contDiffAt (hJ.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp
      w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).hasLineDerivAt (axis i)
  have he (w : Label) (hw : w ∈ strip J) :
      spatial i f w = fderiv ℝ f w (0,axis i) := (hd w hw).lineDeriv
  refine ⟨((hf.fderiv_of_isOpen hJ (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0:ℝ),axis i)))).congr (fun w hw => he w hw),?_⟩
  intro w hw
  rw [he w hw]
  exact hd w hw

namespace Rising
variable (h : Rising J f)
include h

theorem open_strip : IsOpen (strip J) := h.open_set.prod isOpen_univ

theorem smooth_Φ : ContDiffOn ℝ ∞ (Φ f) (strip J) :=
  pointMap.contDiff.comp_contDiffOn (contDiffOn_snd.prodMk h.smooth)

theorem speed_eq {w : Label} (hw : w ∈ strip J) :
    speed f w = fderiv ℝ f w (1,0) := by
  have hd := (h.smooth.contDiffAt (h.open_strip.mem_nhds hw)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2))).deriv

theorem smooth_speed : ContDiffOn ℝ ∞ (speed f) (strip J) :=
  ((h.smooth.fderiv_of_isOpen h.open_strip (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((1:ℝ),(0:Plane))))).congr fun _ hw => h.speed_eq hw

theorem deriv {w : Label} (hw : w ∈ strip J) :
    HasDerivAt (fun s => f (s,w.2)) (speed f w) w.1 := by
  have hd := (h.smooth.contDiffAt (h.open_strip.mem_nhds hw)).differentiableAt (by simp)
  rw [h.speed_eq hw]
  exact hd.hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2))

theorem time : TimeRegular J f (speed f) where
  interval := h.interval
  continuous := h.smooth_speed.continuousOn
  derivative t ht y := (h.deriv (w := (t,y)) ⟨ht,mem_univ _⟩).hasDerivWithinAt
  singleton t he := by
    have hs : IsOpen ({t} : Set ℝ) := he ▸ h.open_set
    exact False.elim (not_isOpen_singleton t hs)

theorem spatial : SpatialRegular J f := by
  have hh (i) := spatial_regular_step h.open_set h.smooth i
  have hh' (i j) := spatial_regular_step h.open_set (hh j).1 i
  exact ⟨h.smooth.continuousOn,fun i => (hh i).2,fun i => (hh i).1.continuousOn,
    fun i j => (hh' i j).2,fun i j => (hh' i j).1.continuousOn⟩

end Rising
end Curvature.Parabolic.Graph
