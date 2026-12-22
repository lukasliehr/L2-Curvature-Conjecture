import Curvature.Optical.ParallelFrame.Evolution
import Curvature.Measure.Coarea.Boundary
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth ambient representatives of parallel columns

For `st:fd096-1:frame-evolution` the connection is supplied by
open germs. Extend the coefficient, stretch a fixed auxiliary
interval by the signed terminal time and evaluate its solution at
one. The resulting representative also works across both caps.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂)
open Heat.Plane (Comparable)
open ParameterODE

local notation "Endo" => (X →L[ℝ] X)

variable {s Λ : ℝ} {P : ℝ → Comparable Λ} {A : ℝ × X → Endo}
    {e₀ : X → Basis₂} {e : ℝ → X → Basis₂}

theorem extend_connection (ha : ∀ z ∈ strip s, Coarea.ExtendsAt ∞ (strip s) z A) :
    ∃ B, ContDiff ℝ ∞ B ∧ EqOn B A (strip s) := by
  classical
  have hc : IsClosed (strip s) := isClosed_Icc.prod isClosed_univ
  let V (z : ℝ × X) : Set Endo := if z ∈ strip s then {A z} else univ
  have hV (z) : Convex ℝ (V z) := by
    unfold V
    split
    · exact convex_singleton _
    exact convex_univ
  have hl (z) : ∃ U ∈ 𝓝 z, ∃ B : ℝ × X → Endo,
      ContMDiffOn 𝓘(ℝ,ℝ × X) 𝓘(ℝ,Endo) ∞ B U ∧ ∀ y ∈ U, B y ∈ V y := by
    by_cases hz : z ∈ strip s
    · obtain ⟨B,U,ho,hm,hb,he⟩ := ha z hz
      refine ⟨U,ho.mem_nhds hm,B,contMDiffOn_iff_contDiffOn.mpr hb,fun y hy => ?_⟩
      unfold V
      split
      · rename_i h
        exact mem_singleton_iff.mpr (he ⟨h,hy⟩)
      exact mem_univ _
    exact ⟨(strip s)ᶜ,hc.isOpen_compl.mem_nhds hz,fun _ => 0,contMDiffOn_const,
      fun y hy => by unfold V; rw [if_neg hy]; exact mem_univ _⟩
  obtain ⟨B,hB⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ,ℝ × X) (n := ⊤) hV hl
  exact ⟨B,contMDiff_iff_contDiff.mp B.contMDiff,fun z hz => by
    simpa only [V,if_pos hz,mem_singleton_iff] using hB z⟩

set_option backward.isDefEq.respectTransparency false in
private theorem rescaled_smooth (hB : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun z : ℝ × X => solve (zero_le_one : (0:ℝ) ≤ 1)
      (fun r => scaleFamily 0 (coefficient A) (r,z)) 1 1) := by
  have hc : ContDiff ℝ ∞ (coefficient A) := by
    let L : Endo →L[ℝ] Endo →L[ℝ] Endo := ContinuousLinearMap.compL ℝ X X X
    have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := Endo) (F := Endo →L[ℝ] Endo) L
    exact hL.comp hB.neg
  have hh : ContDiff ℝ ∞ (scaleFamily 0 (coefficient A)) := by
    unfold scaleFamily scaled stretch
    exact (contDiff_snd.fst.sub contDiff_const).smul (hc.comp (by fun_prop))
  exact contDiffOn_univ.mp ((solve_smooth zero_lt_one isOpen_univ hh.contDiffOn 1).comp
    (f := fun z => (1,z)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hz => ⟨right_mem_Icc.mpr zero_le_one,hz⟩))

theorem Evolution.extension (d : Evolution s P A e₀ e)
    (ha : ∀ z ∈ strip s, Coarea.ExtendsAt ∞ (strip s) z A)
    (hi : ∀ i, ContDiff ℝ ∞ (fun x => e₀ x i)) (i : Fin 2) :
    ∃ V : ℝ × X → X, ContDiff ℝ ∞ V ∧ EqOn V (fun z => e z.1 z.2 i) (strip s) := by
  obtain ⟨B,hB,hBA⟩ := extend_connection ha
  have hp := propagate_smooth d.duration d.connection
  have hu : EqOn (fun z : ℝ × X => propagate d.duration A z (e₀ z.2 i))
      (fun z => e z.1 z.2 i) (strip s) := by
    refine d.unique (hp.clm_apply ((hi i).comp_contDiffOn contDiffOn_snd))
      (fun x => propagate_zero _ _ _ _) ?_
    rintro ⟨t,x⟩ ⟨ht,_⟩
    unfold vectorDt
    rw [(propagate_derivative d.duration d.connection ht x (e₀ x i)).derivWithin
      (uniqueDiffOn_Icc d.duration _ ht)]
    exact neg_add_cancel _
  refine ⟨_,(rescaled_smooth hB).clm_apply ((hi i).comp contDiff_snd),fun z hz => ?_⟩
  refine Eq.trans ?_ (hu hz)
  change _ = propagate d.duration A z (e₀ z.2 i)
  rw [propagate,rescale d.duration.le
    (time_continuous (coefficient_smooth d.connection).continuousOn hz.2) 1 hz.1]
  have he : (fun r : Icc (0:ℝ) 1 => scaleFamily 0 (coefficient B) (r,z)) =
      (fun r : Icc (0:ℝ) 1 => scaled 0 z.1 (fun t => coefficient A (t,z.2)) r) := by
    funext r
    simp only [scaleFamily,scaled,coefficient,hBA
      (show (stretch 0 z.1 r,z.2) ∈ strip s from ⟨stretch_maps hz.1 r.property,hz.2⟩)]
  unfold solve coeff
  rw [he]
  rfl

end Curvature.Optical.ParallelFrame
