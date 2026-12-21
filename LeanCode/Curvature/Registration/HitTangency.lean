import Curvature.Registration.HitTangency.Contact
import Curvature.Registration.Registered
import Curvature.Registration.HitHeight
import Curvature.Introduction.Development.ComparisonLeaf
import Curvature.Green.EndCores

/-!
# Clock comparison by maximal tangency

For Step 2 of `st:P0-match:causal:local`, a positive excess attains
a maximum by decay of the integrated lapse deficit. At every maximizer
the two actual spacelike levels satisfy the direct maximal graph
equation in common coordinates. Tangency makes the maximum set open.
The target segment of a registration then supplies the reverse hit.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration

private theorem le_of_contact {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    (hn : ¬CompactSpace M) {H d : M → ℝ} {s : ℝ} (hc : Continuous H)
    (ht : Tendsto d (cocompact M) (𝓝 0)) (hb : ∀ x, H x ≤ s + d x)
    (hl : ∀ x, (∀ y, H y ≤ H x) → ∀ᶠ y in 𝓝 x, H y = H x) (x : M) :
    H x ≤ s := by
  by_contra! h
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp (ht.eventually (gt_mem_nhds (sub_pos.mpr h)))
  have hh (y) (hy : y ∉ K) : H y < H x := by
    have he : d y < H x - s := hs hy
    linarith only [he,hb y]
  have hx : x ∈ K := Classical.byContradiction fun hx => (lt_irrefl _ (hh x hx))
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  have hm (y) : H y ≤ H z := by
    by_cases hy : y ∈ K
    · exact hmax hy
    exact (hh y hy).le.trans (hmax hx)
  let W := {y | H y = H z}
  have hw : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have he : H y = H z := hy
    exact (hl y (fun p => (hm p).trans_eq he.symm)).mono fun _ hp => hp.trans he
  have hclosed : IsClosed W := isClosed_eq hc continuous_const
  have hall := (show IsClopen W from ⟨hclosed,hw⟩).eq_univ ⟨z,rfl⟩
  have hu : K = univ := eq_univ_of_forall fun y => by
    have he : H y = H z := show y ∈ W from hall.symm ▸ mem_univ y
    exact Classical.byContradiction fun hy => (hh y hy).not_ge ((hm x).trans_eq he.symm)
  exact hn (isCompact_univ_iff.mp (hu ▸ hK))

namespace WaveHit.Registered

open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) M']
    [IsManifold R ∞ M] [IsManifold R ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField R M} {g' : BilinearField R M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    {d : Development D R J g t ι F} {d' : Development D R J' g' t' ι' F'}
    {a b w : ℝ} (h : Registered d d' a b w) (h' : Registered d' d a b w)
    (hd : d.Smooth) (hd' : d'.Smooth)

include h h' hd hd'

theorem height_upper (hn : ¬CompactSpace D.M) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) w) (x : D.M) :
    height d d' a b s x ≤ s := by
  have ht := h'.mem hs
  have hc := height_smooth d d' hd hd' h.segment h'.lapse ht (fun y => h.hit y s hs)
  refine le_of_contact hn hc.continuous h.deficit
    (fun y => height_le d d' h.segment h'.lapse h.rate ht (h.hit y s hs)) ?_ x
  intro z hmax
  obtain ⟨e,he,hw⟩ := height_germ d d' hd hd' h.segment h'.lapse ht (h.hit z s hs)
  exact HitTangency.contact d d' hd hd' h.segment ht hc
    (height_hit d d' ht (h.hit z s hs)).1 hmax he.isometry hw

theorem height_eq (ha : d.Admissible) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) w) (x : D.M) :
    height d d' a b s x = s := by
  obtain ⟨c,hc,_⟩ := ha.initial_end
  have hn := (Green.endChart_cores c D.metric D.complete hc (by norm_num : (1:ℝ) < 2)).2.2
  have hup := h.height_upper h' hd hd' hn hs x
  obtain ⟨hr,y,e,he,hseg,hseg',hF⟩ :=
    height_witness d d' hd h.segment h'.lapse (h'.mem hs) (h.hit x s hs)
  let r := height d d' a b s x
  have hrw : r ∈ Ioo (0:ℝ) w := ⟨hr.1,hup.trans_lt hs.2⟩
  have hrev : OneHit d' d a b r y s := by
    refine ⟨⟨hs.1,hs.2.trans h.width⟩,e.symm,he.symm,hseg',?_⟩
    rw [← hF,e.left_inv (hseg _ (right_mem_Icc.mpr hr.1.le)),d.product.level _ (h.mem hrw)]
  exact le_antisymm hup ((hrev.eq_height hd' h'.segment h.lapse).trans_le
    (h'.height_upper h hd' hd hn hrw y))

/-- The comparison applies to any witness containing the source
segment. Only the reverse inequality uses the two-segment witness. -/
theorem hit_time (ha : d.Admissible) :
    ∀ s ∈ Ioo (0:ℝ) w, ∀ x r, OneHit d d' a b s x r → r = s :=
  fun _ hs x _ hr => (hr.eq_height hd h.segment h'.lapse).trans (h.height_eq h' hd hd' ha hs x)

end WaveHit.Registered
end Curvature.Registration
