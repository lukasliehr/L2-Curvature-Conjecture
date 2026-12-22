import Curvature.Optical.Acceleration.Comparison
import Curvature.Optical.CutSlots

/-!
# Intrinsic curvature on the ambient fibres of a closed slab

For `st:ff098-1:cut` and `st:ff098-1:slots`, a positive product
chart and a chart adapted to the cut need not be the same.
The curvature values on the entire four-dimensional tangent space
are independent of both choices, by their common limits from the
open time interval.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "Z" => ℝ × E

def cutCurvature (p : ℝ × M) : Tensor (Tangent E p) 0 4 :=
  letI := tangent_finite S p.2
  let L := linear (chart_mem_maximalAtlas (I := S) (n := ∞) p.2) (mem_chart_source E p.2)
  pull L.toLinearMap 4 (d.tensorIn (chartAt E p.2) (coords (chartAt E p.2) p))

theorem cutCurvature_in_chart (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ cylinder a c M) (hx : p.2 ∈ χ.source) (u v w y : Tangent E p) :
    letI := tangent_finite S p.2
    Bel.value (d.cutCurvature p) u v w y =
      Bel.value (d.tensorIn χ (coords χ p)) (linear hχ hx u) (linear hχ hx v)
        (linear hχ hx w) (linear hχ hx y) := by
  letI := tangent_finite S p.2
  let B (ρ : OpenPartialHomeomorph M E) (hρ : ρ ∈ maximalAtlas S ∞ M)
      (hz : p.2 ∈ ρ.source) (t : ℝ) :=
    d.curvatureIn ρ (t,ρ p.2) (linear hρ hz ∘ ![u,v,w,y])
  have hc (ρ : OpenPartialHomeomorph M E) (hρ : ρ ∈ maximalAtlas S ∞ M) (hz : p.2 ∈ ρ.source) :
      ContinuousWithinAt (B ρ hρ hz) (Ioo a c) p.1 := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => Z) ℝ
      (linear hρ hz ∘ ![u,v,w,y])
    have hg := ((d.curvatureIn_ext hρ hp hz).regular (mem hp.1)).continuousWithinAt
    exact L.continuous.continuousAt.comp_continuousWithinAt
      (hg.comp (f := fun t => (t,ρ p.2)) (continuousWithinAt_id.prodMk continuousWithinAt_const)
        (fun _ ht => mem (Ioo_subset_Icc_self ht)))
  let ρ := chartAt E p.2
  have hρ := chart_mem_maximalAtlas (I := S) (n := ∞) p.2
  have hz := mem_chart_source E p.2
  have he : B ρ hρ hz p.1 = B χ hχ hx p.1 := by
    have hh : p.1 ∈ closure (Ioo a c) := by rw [closure_Ioo d.lt.ne]; exact hp.1
    apply sub_eq_zero.mp
    apply ((hc ρ hρ hz).sub (hc χ hχ hx)).eq_const_of_mem_closure hh
    intro t ht
    let q : times a c × M := (⟨t,ht⟩,p.2)
    exact sub_eq_zero.mpr ((d.curvature_box hρ (q := q) hz u v w y).trans
      (d.curvature_box hχ (q := q) hx u v w y).symm)
  rw [Bel.value,cutCurvature,Tensor.covariant_apply _ Fin.elim0]
  refine (value_pull (linear hρ hz).toLinearMap (d.tensorIn ρ (coords ρ p)) ![u,v,w,y]).trans ?_
  rw [value,← Tensor.covariant_apply,tensorIn,LinearEquiv.apply_symm_apply,d.tensorIn_apply]
  exact he

theorem cutCurvature_weyl (hp : p ∈ d.domain) :
    letI := tangent_finite S p.2
    Bel.IsWeyl (d.flat p hp) (d.cutCurvature p) := by
  letI := tangent_finite S p.2
  have hs := d.screen_valid hp
  have hd : finrank ℝ (Tangent E p) = 4 := by
    rw [finrank_prod,tangent_finrank (I := S),← finrank_prod]
    exact d.interior.dimension_four
  obtain ⟨e,he⟩ := exists_ortho_frame (B := (d.screen p hp).gamma)
    (fun u v => hs.symm u v) hs.positive (hs.finrank_plane.trans (show
      finrank ℝ (Tangent E p) - 2 = 2 by rw [hd]))
  obtain ⟨b,hb,_⟩ := Contraction.adapted hs he hd
  let ρ := chartAt E p.2
  have hρ := chart_mem_maximalAtlas (I := S) (n := ∞) p.2
  have hz := mem_chart_source E p.2
  let b' := b.map (linear hρ hz)
  have hb' : Observer.LorentzFrame (d.flatIn hρ hp hz).toLinearMap b' 0 :=
    fun i j => (d.flat_coordinates hρ hp hz (b i) (b j)).symm.trans (hb i j)
  have hF : Bel.entries b (d.cutCurvature p) = Bel.entries b' (d.tensorIn ρ (coords ρ p)) := by
    funext i j k l
    rw [Bel.entries_apply,Bel.entries_apply]
    exact d.cutCurvature_in_chart hρ hp.1 hz _ _ _ _
  apply Bel.isWeyl_of_entries (b := b) hb
  rw [hF]
  exact (d.tensorIn_vacuum hρ hp hz).entries hb'

end Curvature.Optical.ClosedData
