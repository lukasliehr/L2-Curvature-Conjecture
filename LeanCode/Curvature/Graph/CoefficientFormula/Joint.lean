import Curvature.Graph.CoefficientFormula.Fields
import Curvature.Graph.CoefficientFormula.Smooth
import Curvature.Graph.FirstJets
import Curvature.Graph.SmoothMap.Basic

/-!
# Joint smoothness in the initial label, time and slope

The neighbourhood for `st:fd030-3:coefficients` is the part of
the open flow box in which the first jet lies in the good locus.
It contains both time faces, the closed set of permitted slopes
and the entire extended spatial patch.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram good)
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

theorem one_smooth : ContDiffOn ℝ ∞ (one O α i) (Einstein.NormalFlow.box Z.c.T univ) :=
  ((SpatialFlow.matrix_smooth O α i).fderiv_of_isOpen (isOpen_openSlab _) (m := ∞)
    (by simp)).comp (Strip.path_smooth O α i) fun z hz =>
      FirstJets.path_mem_open O α i hz.1 z.2

theorem joint_smooth :
    ∃ U : Set (X × ℝ × Slope), IsOpen U ∧
      (Labels.extended Z.selection i : Set X) ×ˢ
        (Strip.times Z ×ˢ closedBall (0:Slope) (FirstJets.slope Z.c.C Z.c.a)) ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry (leading O α i)) U ∧
      ContDiffOn ℝ ∞ (Function.uncurry (lower O α i)) U := by
  let box := Einstein.NormalFlow.box Z.c.T univ
  let y (w : X × ℝ × Slope) := (w.2.1,w.1)
  let V := y ⁻¹' box
  let c (w : X × ℝ × Slope) := FirstJets.entry O α i (y w) w.2.2
  have hy : ContDiff ℝ ∞ y := contDiff_snd.fst.prodMk contDiff_fst
  have ho : IsOpen V := (SpatialFlow.open_box _).preimage hy.continuous
  have he : ContDiffOn ℝ ∞ c V :=
    (FirstJets.entry_smooth O α i).comp
      (hy.contDiffOn.prodMk contDiffOn_snd.snd) (fun _ hw => ⟨hw,trivial⟩)
  let S := V ∩ c ⁻¹' good
  have hc : ContDiffOn ℝ ∞ c S := he.mono inter_subset_left
  have hs : MapsTo c S good := fun _ h => h.2
  have hz : MapsTo y S box := fun _ h => h.1
  refine ⟨S,he.continuousOn.isOpen_inter_preimage ho FirstJets.good_open,?_,
    A_smooth.comp hc hs,?_⟩
  · intro w hw
    exact ⟨⟨Strip.time_flow Z hw.2.1,trivial⟩,FirstJets.entry_good O α i hw.2.1 hw.1
      (mem_closedBall_zero_iff.mp hw.2.2)⟩
  · exact ((B_smooth.comp hc hs).clm_apply
      ((SpatialFlow.R_smooth O α i).comp hy.contDiffOn hz)).add
        ((C_smooth.comp hc hs).clm_apply ((one_smooth O α i).comp hy.contDiffOn hz))

theorem working_smooth :
    let S := (Labels.working Z.selection i : Set X) ×ˢ
      SmoothMap.jetDomain (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)
    ContDiffOn ℝ ∞ (Function.uncurry (leading O α i)) S ∧
    ContDiffOn ℝ ∞ (Function.uncurry (lower O α i)) S := by
  intro S
  obtain ⟨U,_,hs,ha,hb⟩ := joint_smooth O α i
  have h : S ⊆ U := fun _ hw => hs ⟨Labels.working_sub _ i hw.1,
    abs_le.mp hw.2.1.le,mem_closedBall_zero_iff.mpr hw.2.2.le⟩
  exact ⟨ha.mono h,hb.mono h⟩

end Curvature.Graph.CoefficientFormula
