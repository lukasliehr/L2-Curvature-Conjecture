import Curvature.WaveAtlas.Flow.Velocity
import Curvature.WaveAtlas.Input.Domains

/-!
# Full normal maps in a filled wave patch

Use the full spatial specialization of `st:einstein-c:flow`
with erosion width cT. Both end and ball patches have a graph
margin over the closure of F when cT ≤ r/32.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Weighted (X)
open Einstein (point spacetime spacePart Sym)
open Einstein.CanonicalData (Field)
open Einstein.Iteration (openSlab isOpen_openSlab)
open Einstein.NormalFlow (W V gradient)

namespace Patch
open Flow
variable {Λ T J : ℝ} {Ω : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G) {t : ℝ} {x y : X}

abbrev Y (_P : Patch Λ T J Ω h k G) := Einstein.NormalFlow.Y T univ G
abbrev Z (_P : Patch Λ T J Ω h k G) := Einstein.NormalFlow.Z T univ G

def Xinv (_P : Patch Λ T J Ω h k G) (p : ℝ × X) : X :=
  (Einstein.NormalFlow.inverse T univ G (spacetime p)).2

def chart (P : Patch Λ T J Ω h k G) : OpenPartialHomeomorph (ℝ × X) Einstein.X :=
  P.flow_setting.chart (c Λ*T)

include P

theorem chart_source : P.chart.source = Einstein.NormalFlow.box T univ :=
  (Einstein.NormalFlow.full P.flow_setting).1

theorem chart_target : P.chart.target = openSlab T :=
  (Einstein.NormalFlow.full P.flow_setting).2.1.trans (Einstein.NormalFlow.slab_univ T)

theorem flow_mem (ht : t ∈ Ioo (-T) T) (x : X) :
    (t,x) ∈ Einstein.NormalFlow.source (2*Λ) T (c Λ*T) univ := by
  change (t,x) ∈ P.chart.source
  rw [P.chart_source]
  exact ⟨ht,trivial⟩

theorem Y_smooth : ContDiffOn ℝ ∞ P.Y (Einstein.NormalFlow.box T univ) :=
  (Einstein.NormalFlow.full P.flow_setting).2.2.2.1

theorem Z_smooth : ContDiffOn ℝ ∞ P.Z (Einstein.NormalFlow.box T univ) :=
  spacetime.contDiff.comp_contDiffOn (contDiffOn_fst.prodMk P.Y_smooth)

theorem Xinv_smooth : ContDiffOn ℝ ∞ P.Xinv (Einstein.NormalFlow.box T univ) :=
  (((Einstein.NormalFlow.full P.flow_setting).2.2.2.2.comp
    spacetime.contDiff.contDiffOn fun _ hp => Einstein.NormalFlow.spacetime_mem.mpr hp)).snd

theorem Y_zero (x : X) : P.Y (0,x) = x := P.flow_setting.initial (mem_univ x)

theorem Y_derivative (ht : t ∈ Ioo (-T) T) (x : X) :
    HasDerivAt (fun s => P.Y (s,x)) (W G (t,P.Y (t,x))) t :=
  P.flow_setting.Y_derivative (P.flow_mem ht x)

theorem Y_velocity (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖deriv (fun s => P.Y (s,x)) t‖ ≤ c Λ := by
  rw [(P.Y_derivative ht x).deriv]
  exact P.flow_setting.W_speed ⟨ht,trivial⟩

theorem Y_displacement (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖P.Y (t,x) - x‖ ≤ c Λ * |t| :=
  P.flow_setting.Y_displacement (P.flow_mem ht x)

theorem Xinv_Y (ht : t ∈ Ioo (-T) T) (x : X) : P.Xinv (t,P.Y (t,x)) = x :=
  congrArg Prod.snd (P.flow_setting.left_inv (P.flow_mem ht x))

theorem Y_Xinv (ht : t ∈ Ioo (-T) T) (x : X) : P.Y (t,P.Xinv (t,x)) = x := by
  have hh : point t x ∈ P.chart.target := by rw [P.chart_target]; exact ht
  have he : point t (P.Y (t,P.Xinv (t,x))) = point t x := P.chart.right_inv hh
  simpa only [Einstein.spacePart_point] using congrArg spacePart he

theorem Xinv_displacement (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖P.Xinv (t,x) - x‖ ≤ c Λ * |t| := by
  have hh := P.Y_displacement ht (P.Xinv (t,x))
  rwa [P.Y_Xinv ht,norm_sub_rev] at hh

theorem Y_unique (Y' : ℝ × X → X) (h₀ : ∀ x, Y' (0,x) = x)
    (hd : ∀ t ∈ Ioo (-T) T, ∀ x, HasDerivAt (fun s => Y' (s,x)) (W G (t,Y' (t,x))) t) :
    EqOn P.Y Y' (Einstein.NormalFlow.box T univ) := by
  have hδ : 0 < (2*Λ)^2*T := mul_pos (sq_pos_of_pos P.flow_setting.positive) P.time.1
  rintro ⟨t,x⟩ ht
  apply P.flow_setting.curve_unique hδ (x := x) (y := fun s => Y' (s,x))
    (fun _ _ => mem_univ _) (h₀ x)
  · rw [P.flow_setting.radius_full]
    exact fun s hs => hd s hs x
  · rw [P.flow_setting.radius_full]
    exact ht.1

omit P in
theorem stays {ι : Type*} {r R : ℝ} (i : Option ι)
    (P : Patch Λ T J (Domains.Ω r R i) h k G)
    (hr : 0 < r) (hc : c Λ*T ≤ r/32) (ht : t ∈ Ioo (-T) T)
    (hx : x ∈ closure (Domains.F r R i : Set X)) :
    P.Z (t,x) ∈ Einstein.NormalFlow.slab T (Domains.Ω r R i) :=
  Einstein.NormalFlow.point_mem.mpr ⟨ht,Domains.margin hr R i hx
    ((P.Y_displacement ht x).trans ((mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le
      (sq_nonneg _)).trans hc))⟩

end Patch
end Curvature.WaveAtlas
