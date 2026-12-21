import Curvature.Introduction.CauchyRestriction.Data

/-!
# Hitting every retained level

For `st:finite-P1:cauchy-restriction`, a missed higher level confines
the retained tail to a closed clock interval inside the cut. In particular
it has no ambient limit. The resulting ambient extension contradicts the
ambient Cauchy hypothesis. The other end follows by reversal.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal.Ambient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T : ∀ p : M, TangentSpace I p} {γ : ℝ → M}
    {D J A : Time.Domain} {s : ℝ} {t : M → ℝ} {B : Set M}
    (h : Ambient I g T B t J)

include h

theorem below (hc : Curve I g T D γ) (r : D) (hr : t (γ r.val) < s)
    (hm : ¬∃ u : D, t (γ u.val) = s) :
    ∀ x ∈ D.carrier, t (γ x) < s := by
  intro x hx
  by_contra! hge
  have hrx : r.val ≤ x := by
    by_contra! hlt
    exact (h.increasing hc hx r.property hlt).not_ge (hr.le.trans hge)
  have he := (h.continuous.comp_continuousOn hc.continuous).mono
    (D.connected.out r.property hx)
  obtain ⟨z,hz,hz'⟩ := Introduction.AtlasBackground.intermediate hrx he
    (show s ∈ Icc (t (γ r.val)) (t (γ x)) from ⟨hr.le,hge⟩)
  exact hm ⟨⟨z,D.connected.out r.property hx hz⟩,hz'⟩

theorem no_limit_above (hc : Curve I g T D γ) (hi : Restricted D A γ t)
    (r : D) (hs : s ∈ A.carrier) (hbelow : ∀ x ∈ D.carrier, t (γ x) < s) :
    ¬ ∃ p : M, Tendsto (fun u : D => γ u.val) atTop (𝓝 p) := by
  rcases hi.upper with ⟨x,hx,he⟩|hn
  · rcases (A.ends_iff _).mp he with hm|hm
    · obtain ⟨a,ha,b,hb,hab⟩ := D.proper
      exact False.elim ((h.increasing hc ha hx.1 (hab.trans_le (hx.2 hb))).not_ge
        (hm.2 (hi.inside a ha)))
    exact False.elim ((hbelow x hx.1).not_ge (hm.2 hs))
  rintro ⟨p,hp⟩
  apply hn
  refine ⟨p,?_,hp⟩
  letI : Nonempty D := ⟨r⟩
  have he : t p ∈ Icc (t (γ r.val)) s := isClosed_Icc.mem_of_tendsto
    ((h.continuous.tendsto p).comp hp) (by
      filter_upwards [eventually_ge_atTop r] with u hu
      exact ⟨(h.increasing hc).monotoneOn r.property u.property hu,(hbelow u.val u.property).le⟩)
  exact A.connected.out (hi.inside _ r.property) hs he

theorem hit_above (ha : A.carrier ⊆ J.carrier) (hc : Curve I g T D γ) (hi : Restricted D A γ t)
    (r : D) (hs : s ∈ A.carrier) (hr : t (γ r.val) < s) :
    ∃ u : D, t (γ u.val) = s := by
  by_contra hm
  have hbelow := h.below hc r hr hm
  have hn := h.no_limit_above hc hi r hs hbelow
  have hlater : ∃ x ∈ D.carrier, r.val < x := by
    by_contra! he
    apply hn
    refine ⟨γ r.val,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop r] with u hu
    exact congrArg γ (le_antisymm hu (he _ u.property))
  let c := t (γ r.val) - r.val
  have he : r.val + c = t (γ r.val) := add_sub_cancel _ _
  have j : Join D J r.val c := ⟨r.property,he.symm ▸ h.inside _,hlater⟩
  obtain ⟨l,hl,ht,hcl⟩ := h.line (γ r.val)
  have hj : l (r.val + c) = γ r.val := by rwa [he]
  have hi' : Inextendible B j.domain (Join.glue r.val c l γ) :=
    ⟨j.lower h.continuous h.inside h.boundary ht, j.upper hj hn⟩
  obtain ⟨u,hu,_⟩ := (h.cauchy s (ha hs)).future (j.curve hcl hc hj) hi'
  rcases le_total u.val r.val with hu'|hu'
  · rw [Join.glue_left _ _ _ hu',ht _ (u.property.1 hu')] at hu
    exact hr.not_ge (hu.symm.trans_le ((add_le_add_left hu' c).trans_eq he))
  rw [Join.glue_right hj hu'] at hu
  exact (hbelow _ (u.property.2 hu')).ne hu

theorem hit (ha : A.carrier ⊆ J.carrier) (hc : Curve I g T D γ) (hi : Restricted D A γ t)
    (hs : s ∈ A.carrier) : ∃! u : D, t (γ u.val) = s := by
  suffices he : ∃ u : D, t (γ u.val) = s by
    obtain ⟨u,hu⟩ := he
    exact ⟨u,hu,fun x hx => Subtype.ext ((h.increasing hc).injOn x.property u.property
      (hx.trans hu.symm))⟩
  obtain ⟨a,ha',_⟩ := D.proper
  let r : D := ⟨a,ha'⟩
  rcases lt_trichotomy (t (γ a)) s with hr|hr|hr
  · exact h.hit_above ha hc hi r hs hr
  · exact ⟨r,hr⟩
  have hsub : A.reflect.carrier ⊆ J.reflect.carrier := fun _ hx => ha hx
  have hs' : -s ∈ A.reflect.carrier := by simpa using hs
  obtain ⟨x,hx⟩ := h.reverse.hit_above hsub hc.reverse hi.reverse (D.neg r) hs'
    (by simpa [r] using hr)
  exact ⟨D.negNeg x,neg_injective hx⟩

end Curvature.Causal.Ambient
