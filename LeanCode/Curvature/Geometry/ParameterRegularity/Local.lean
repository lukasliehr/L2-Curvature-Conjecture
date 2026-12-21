import Curvature.Geometry.ParameterRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Locality of the parameter regularity condition

For `st:fd010-1:normal-regularity` and `st:finite-P1:cauchy-restriction`,
points at the two included ends
have relative product neighbourhoods with nondegenerate time intervals.
The same time germ computes each within-derivative on a smaller box.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain)

variable {d : ℕ} {I : Set ℝ} {U : Set (Domain d)}
    {D : Set (ℝ × Domain d)} {z : ℝ × Domain d}

theorem relative_box (hI : I.OrdConnected) (hne : (interior I).Nonempty) (hU : IsOpen U)
    (hz : z ∈ I ×ˢ U) (hD : D ∈ 𝓝[I ×ˢ U] z) :
    ∃ (K : Set ℝ) (V : Set (Domain d)), z ∈ K ×ˢ V ∧ K.OrdConnected ∧
      (interior K).Nonempty ∧ IsOpen V ∧ K ×ˢ V ⊆ D ∧ K ⊆ I ∧
      ∀ s ∈ K, K ∈ 𝓝[I] s := by
  obtain ⟨O,hO,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hD
  obtain ⟨A,W,ha,ht,hw,hx,hs⟩ := mem_nhds_prod_iff'.mp hO
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ha.mem_nhds ht)
  let K := Ioo a b ∩ I
  have hc : z.1 ∈ closure (interior I) := by
    rw [(hI.convex (𝕜 := ℝ)).closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hz.1
  have hk : (interior K).Nonempty := by
    rw [show K = Ioo a b ∩ I from rfl,interior_inter,isOpen_Ioo.interior_eq]
    exact mem_closure_iff.mp hc _ isOpen_Ioo hab
  refine ⟨K,W ∩ U,⟨⟨hab,hz.1⟩,hx,hz.2⟩,ordConnected_Ioo.inter hI,hk,
    hw.inter hU,?_,inter_subset_right,?_⟩
  · exact fun _ h => ho ⟨hs ⟨hsub h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  · exact fun _ h => inter_mem (mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds h.1)) self_mem_nhdsWithin

theorem box_mem {K : Set ℝ} {V : Set (Domain d)} (hz : z ∈ K ×ˢ V)
    (hK : K ∈ 𝓝[I] z.1) (hV : IsOpen V) : K ×ˢ V ∈ 𝓝[I ×ˢ U] z := by
  obtain ⟨t,x⟩ := z
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hK (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz.2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Domain d → E}

theorem OnBoxes.of_local (h : ∀ z ∈ D, ∃ W ∈ 𝓝[D] z, OnBoxes W f) : OnBoxes D f := by
  intro I U hI hne hU hs
  have hp (z) (hz : z ∈ I ×ˢ U) :
      ∃ (K : Set ℝ) (V : Set (Domain d)), z ∈ K ×ˢ V ∧
        Regular K V f ∧ K ⊆ I ∧ ∀ s ∈ K, K ∈ 𝓝[I] s := by
    obtain ⟨W,hw,hf⟩ := h _ (hs hz)
    obtain ⟨K,V,hz',hk,hk',hv,ht,hs',hh⟩ :=
      relative_box hI hne hU hz (nhdsWithin_mono _ hs hw)
    exact ⟨K,V,hz',hf K V hk hk' hv ht,hs',hh⟩
  have hi := uniqueDiffOn_convex (hI.convex (𝕜 := ℝ)) hne
  refine ⟨hI,hne,hU,fun l => ⟨?_,?_,?_,?_⟩⟩
  · intro z hz
    obtain ⟨K,V,hz',hf,_,hh⟩ := hp z hz
    exact ((hf.level l).continuous z hz').mono_of_mem_nhdsWithin
      (box_mem hz' (hh _ hz'.1) hf.openSpace)
  · intro i t ht x hx
    obtain ⟨K,V,hz',hf,_⟩ := hp (t,x) ⟨ht,hx⟩
    exact (hf.level l).hasSpace i t hz'.1 x hz'.2
  · intro t ht x hx
    obtain ⟨K,V,hz',hf,_,hh⟩ := hp (t,x) ⟨ht,hx⟩
    exact ((hf.level l).hasTime t hz'.1 x hz'.2).mono_of_mem_nhdsWithin (hh _ hz'.1)
      |>.differentiableWithinAt.hasDerivWithinAt
  · intro z hz
    obtain ⟨K,V,hz',hf,hk,hh⟩ := hp z hz
    have hc : ContinuousOn (time I (spatial l f)) (K ×ˢ V) :=
      (hf.level l).continuousTime.congr fun y hy =>
        derivWithin_of_mem_nhdsWithin (hh _ hy.1) (hi _ (hk hy.1))
          ((hf.level l).hasTime _ hy.1 _ hy.2).differentiableWithinAt
    exact (hc z hz').mono_of_mem_nhdsWithin (box_mem hz' (hh _ hz'.1) hf.openSpace)

variable {t : ℝ} {x : Domain d}

theorem Regular.time_path (h : Regular I U f) (hx : x ∈ U) :
    ContDiffOn ℝ 1 (fun s => f (s,x)) I := by
  rw [contDiffOn_one_iff_derivWithin h.uniqueDiff]
  refine ⟨fun s hs => (h.base.hasTime s hs x hx).differentiableWithinAt,?_⟩
  exact h.base.continuousTime.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun s hs => ⟨hs,hx⟩)

theorem OnBoxes.time_path (h : OnBoxes D f) (hI : I.OrdConnected) (hne : (interior I).Nonempty)
    (ho : IsOpen U) (ht : t ∈ I) (hx : x ∈ U) (hd : D ∈ 𝓝[I ×ˢ U] (t,x)) :
    ContDiffWithinAt ℝ 1 (fun s => f (s,x)) I t := by
  obtain ⟨J,V,hz,hj,hn,hv,hs,_,hJ⟩ :=
    relative_box hI hne ho (show (t,x) ∈ I ×ˢ U from ⟨ht,hx⟩) hd
  exact ((h J V hj hn hv hs).time_path hz.2 t hz.1).mono_of_mem_nhdsWithin (hJ t hz.1)

end Curvature.Parameter
