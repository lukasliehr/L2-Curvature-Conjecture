import Curvature.Registration.Global.Scales.Window
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous induction for two provisional comparisons

Corollary 120.27 (`st:global-maximal:a-priori`). The closed comparison
set extends to the right whenever both bounds improve strictly along a
whole prefix. Work up to any included time, so that no value of either
function at an unattained endpoint is used.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Registration.Global

theorem two_comparisons {J : Time.Forward} {f g : J → ℝ} {K v : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h₀ : f ⟨0,J.zero⟩ ≤ K ∧ v ≤ g ⟨0,J.zero⟩)
    (step : ∀ b : J, (∀ s ∈ Icc (⟨0,J.zero⟩ : J) b, f s ≤ K ∧ v ≤ g s) →
      f b < K ∧ v < g b) (b : J) :
    ∀ s ∈ Icc (⟨0,J.zero⟩ : J) b, f s ≤ K ∧ v ≤ g s := by
  let Z : Set J := {s | f s ≤ K} ∩ {s | v ≤ g s}
  let U : Set J := {s | f s < K} ∩ {s | v < g s}
  have hc : IsClosed Z := (isClosed_le hf continuous_const).inter
    (isClosed_le continuous_const hg)
  have ho : IsOpen U := (isOpen_lt hf continuous_const).inter
    (isOpen_lt continuous_const hg)
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp ho
  let C := Icc (⟨0,J.zero⟩ : J) b ∩ Z
  have hC : IsClosed (Subtype.val '' C) :=
    ((compact_prefix J b).inter_right hc).image continuous_subtype_val |>.isClosed
  have mem (s : J) (hs : s.val ∈ Subtype.val '' C) : f s ≤ K ∧ v ≤ g s := by
    obtain ⟨t,ht,he'⟩ := hs
    have H : t = s := Subtype.ext he'
    subst t
    exact ht.2
  have full : Icc 0 b.val ⊆ Subtype.val '' C := by
    apply (hC.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ⟨⟨0,J.zero⟩,⟨left_mem_Icc.mpr (J.nonneg b.property),h₀⟩,rfl⟩
    intro t ht hleft
    let a : J := ⟨t,J.connected.out J.zero b.property (Ico_subset_Icc_self ht)⟩
    have ha : a ∈ U := step a fun x hx => mem x (hleft ⟨hx.1,hx.2⟩)
    rw [← he] at ha
    have htV : t ∈ V := ha
    filter_upwards [Ioc_mem_nhdsGT ht.2,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds htV)]
      with r hr hvr
    have hr' : r ∈ Icc 0 b.val := ⟨ht.1.trans hr.1.le,hr.2⟩
    let x : J := ⟨r,J.connected.out J.zero b.property hr'⟩
    have hu : x ∈ U := by rw [← he]; exact hvr
    have hstrict : f x < K ∧ v < g x := hu
    exact ⟨x,⟨⟨hr'.1,hr'.2⟩,hstrict.1.le,hstrict.2.le⟩,rfl⟩
  exact fun s hs => mem s (full ⟨hs.1,hs.2⟩)

end Curvature.Registration.Global
