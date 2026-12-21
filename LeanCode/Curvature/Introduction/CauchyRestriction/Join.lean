import Curvature.Geometry.Causal
import Mathlib.Topology.Piecewise

/-!
# Joining a normal path to a causal tail

For `st:finite-P1:cauchy-restriction`, retain the tail beginning at the
parameter `r`. Before `r` use the normal path with real time `x+c`.
The argument permits a singleton inserted interval, finite missing ends,
and infinite ends.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T : ∀ p : M, TangentSpace I p} {γ l : ℝ → M}
    {D J : Time.Domain} {r c : ℝ} {a b : ℝ} {t : M → ℝ} {B : Set M}

theorem Pieces.shift (h : Pieces I g T γ (a+c) (b+c)) :
    Pieces I g T (fun x => γ (x+c)) a b := by
  suffices hs : ∀ {u v}, Pieces I g T γ u v →
      Pieces I g T (fun x => γ (x+c)) (u-c) (v-c) by
    simpa only [add_sub_cancel_right] using hs h
  intro u v huv
  induction huv with
  | single h => exact .single (Piece.shift (by simpa only [sub_add_cancel] using h))
  | append _ _ h₁ h₂ => exact .append h₁ h₂

structure Join (D J : Time.Domain) (r c : ℝ) : Prop where
  mem : r ∈ D.carrier
  start : r+c ∈ J.carrier
  later : ∃ x ∈ D.carrier, r < x

namespace Join

variable (h : Join D J r c)

def domain : Time.Domain where
  carrier := {u | (u ≤ r → u+c ∈ J.carrier) ∧ (r ≤ u → u ∈ D.carrier)}
  connected := ordConnected_def.mpr fun _ hx _ hy _ hz =>
    ⟨fun hzr => J.connected.out (hx.1 (hz.1.trans hzr)) h.start
      ⟨add_le_add_left hz.1 _,add_le_add_left hzr _⟩,
     fun hrz => D.connected.out h.mem (hy.2 (hrz.trans hz.2)) ⟨hrz,hz.2⟩⟩
  proper := by
    obtain ⟨x,hx,hlt⟩ := h.later
    exact ⟨r,⟨fun _ => h.start,fun _ => h.mem⟩,x,
      ⟨fun hxr => False.elim (hlt.not_ge hxr),fun _ => hx⟩,hlt⟩

def glue (r c : ℝ) (l γ : ℝ → M) (u : ℝ) := if u ≤ r then l (u+c) else γ u

omit [TopologicalSpace M] [ChartedSpace H M] in
theorem glue_left (l γ : ℝ → M) (c : ℝ) {x : ℝ} (hx : x ≤ r) :
    glue r c l γ x = l (x+c) := if_pos hx

omit [TopologicalSpace M] [ChartedSpace H M] in
theorem glue_right (he : l (r+c) = γ r) {x : ℝ} (hx : r ≤ x) :
    glue r c l γ x = γ x := by
  rcases hx.eq_or_lt with rfl|hlt
  · exact (glue_left _ _ _ le_rfl).trans he
  exact if_neg hlt.not_ge

omit [ChartedSpace H M] in
theorem continuous (hl : ContinuousOn l J.carrier) (hγ : ContinuousOn γ D.carrier)
    (he : l (r+c) = γ r) : ContinuousOn (glue r c l γ) h.domain.carrier := by
  apply ContinuousOn.if
  · intro x hx
    have hh : x ∈ frontier (Iic r) := hx.2
    rw [frontier_Iic, mem_singleton_iff] at hh
    rwa [hh]
  · refine hl.comp (continuous_id.add continuous_const).continuousOn ?_
    intro x hx
    have hh : x ∈ closure (Iic r) := hx.2
    rw [closure_Iic] at hh
    exact hx.1.1 hh
  · refine hγ.mono ?_
    intro x hx
    have hh : x ∈ closure (Iic r)ᶜ := hx.2
    rw [compl_Iic, closure_Ioi] at hh
    exact hx.1.2 hh

theorem curve (hl : Curve I g T J l) (hγ : Curve I g T D γ)
    (he : l (r+c) = γ r) : Curve I g T h.domain (glue r c l γ) := by
  refine ⟨h.continuous hl.continuous hγ.continuous he,?_⟩
  have left (a b : ℝ) (ha : a ∈ h.domain.carrier) (hb : b ∈ h.domain.carrier)
      (hab : a < b) (hr : b ≤ r) : Pieces I g T (glue r c l γ) a b :=
    ((hl.pieces _ (ha.1 (hab.le.trans hr)) _ (hb.1 hr) (add_lt_add_left hab c)).shift).congr
      fun _ hx => glue_left _ _ _ (hx.2.trans hr)
  have right (a b : ℝ) (ha : a ∈ h.domain.carrier) (hb : b ∈ h.domain.carrier)
      (hab : a < b) (hr : r ≤ a) : Pieces I g T (glue r c l γ) a b :=
    (hγ.pieces a (ha.2 hr) b (hb.2 (hr.trans hab.le)) hab).congr
      fun _ hx => glue_right he (hr.trans hx.1)
  intro a ha b hb hab
  rcases le_or_gt b r with hbr|hrb
  · exact left a b ha hb hab hbr
  rcases le_or_gt r a with hra|har
  · exact right a b ha hb hab hra
  have hr : r ∈ h.domain.carrier := ⟨fun _ => h.start,fun _ => h.mem⟩
  exact .append (left a r ha hr har le_rfl) (right r b hr hb hrb le_rfl)

include h in
private theorem max_mem {u : ℝ} (hu : r ≤ u → u ∈ D.carrier) :
    max r u ∈ D.carrier := by
  rcases le_total r u with hru|hur
  · rw [max_eq_right hru]
    exact hu hru
  rw [max_eq_left hur]
  exact h.mem

private def tailMap (x : D) : h.domain := by
  refine ⟨max r x.val,?_,fun _ => h.max_mem (fun _ => x.property)⟩
  intro hx
  rw [le_antisymm hx (le_max_left _ _)]
  exact h.start

private theorem cofinal : Tendsto h.tailMap atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [eventually_ge_atTop (⟨max r y.val,h.max_mem y.property.2⟩ : D)] with x hx
  exact (le_max_right r y.val).trans ((show max r y.val ≤ x.val from hx).trans (le_max_right _ _))

omit [ChartedSpace H M] in
theorem upper (he : l (r+c) = γ r)
    (hn : ¬∃ p : M, Tendsto (fun u : D => γ u.val) atTop (𝓝 p)) :
    Upper B h.domain (glue r c l γ) := by
  right
  rintro ⟨p,hp⟩
  apply hn
  refine ⟨p,(hp.comp h.cofinal).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (⟨r,h.mem⟩ : D)] with x hx
  change glue r c l γ (max r x.val) = γ x.val
  rw [max_eq_right (show r ≤ x.val from hx),glue_right he hx]

omit [ChartedSpace H M] in
theorem lower (ht : Continuous t) (hj : ∀ p, t p ∈ J.carrier)
    (hb : ∀ p, t p ∈ J.ends → p ∈ B) (hl : ∀ s ∈ J.carrier, t (l s) = s) :
    Lower B h.domain (glue r c l γ) := by
  by_cases hn : ∃ p : M, Tendsto (fun u : h.domain => glue r c l γ u.val) atBot (𝓝 p)
  · left
    obtain ⟨p,hp⟩ := hn
    have hr : r ∈ h.domain.carrier := ⟨fun _ => h.start,fun _ => h.mem⟩
    letI : Nonempty h.domain := ⟨⟨r,hr⟩⟩
    have hleast : IsLeast J.carrier (t p) := by
      refine ⟨hj p,fun s hs => le_of_tendsto ((ht.tendsto p).comp hp) ?_⟩
      have hm : min r (s-c) ∈ h.domain.carrier := by
        constructor
        · intro _
          rcases le_total r (s-c) with hu|hu
          · rw [min_eq_left hu]
            exact h.start
          rw [min_eq_right hu,sub_add_cancel]
          exact hs
        · intro hu
          rw [le_antisymm (min_le_left _ _) hu]
          exact h.mem
      filter_upwards [eventually_le_atBot (⟨_,hm⟩ : h.domain)] with x hx
      have he : x.val ≤ min r (s-c) := hx
      have hxr := he.trans (min_le_left _ _)
      change t (glue r c l γ x.val) ≤ s
      rw [glue_left _ _ _ hxr,hl _ (x.property.1 hxr)]
      exact le_sub_iff_add_le.mp (he.trans (min_le_right _ _))
    have hpr : t p-c ≤ r := sub_le_iff_le_add.mpr (hleast.2 h.start)
    refine ⟨t p-c,⟨⟨fun _ => ?_,fun hrp => ?_⟩,?_⟩,hb _ ?_⟩
    · rw [sub_add_cancel]
      exact hj p
    · rw [le_antisymm hpr hrp]
      exact h.mem
    · intro u hu
      rcases le_total r u with hru|hur
      · exact hpr.trans hru
      exact sub_le_iff_le_add.mpr (hleast.2 (hu.1 hur))
    · rw [glue_left _ _ _ hpr,sub_add_cancel,hl _ (hj p), J.ends_iff]
      exact .inl hleast
  exact .inr hn

end Join
end Curvature.Causal
