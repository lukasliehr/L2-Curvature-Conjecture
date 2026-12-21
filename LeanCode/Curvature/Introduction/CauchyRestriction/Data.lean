import Curvature.Introduction.CauchyRestriction.Clock
import Curvature.Introduction.CauchyRestriction.Join

/-!
# Ambient and restricted endpoint conditions

For `st:finite-P1:cauchy-restriction`, a curve in the restriction may
have an ambient limit at a missing end if the limiting clock value lies
outside the cut. Retain the membership test until the limiting clock
value has been located inside the cut.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T : ∀ p : M, TangentSpace I p} {γ : ℝ → M}
    {D J A : Time.Domain} {s : ℝ} {t : M → ℝ} {B : Set M}

/-- The ambient properties used in the causal argument. -/
structure Ambient (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (T : ∀ p : M, TangentSpace I p) (B : Set M) (t : M → ℝ) (J : Time.Domain) : Prop where
  continuous : Continuous t
  inside : ∀ p, t p ∈ J.carrier
  boundary : ∀ p, t p ∈ J.ends → p ∈ B
  increasing : ∀ {D γ}, Curve I g T D γ → StrictMonoOn (t ∘ γ) D.carrier
  line : ∀ p, ∃ l : ℝ → M, l (t p) = p ∧ (∀ s ∈ J.carrier, t (l s) = s) ∧ Curve I g T J l
  cauchy : ∀ s ∈ J.carrier, Cauchy I g T B t s

structure Restricted (D A : Time.Domain) (γ : ℝ → M) (t : M → ℝ) : Prop where
  inside : ∀ x ∈ D.carrier, t (γ x) ∈ A.carrier
  lower : (∃ x, IsLeast D.carrier x ∧ t (γ x) ∈ A.ends) ∨
    ¬ ∃ p : M, t p ∈ A.carrier ∧ Tendsto (fun u : D => γ u.val) atBot (𝓝 p)
  upper : (∃ x, IsGreatest D.carrier x ∧ t (γ x) ∈ A.ends) ∨
    ¬ ∃ p : M, t p ∈ A.carrier ∧ Tendsto (fun u : D => γ u.val) atTop (𝓝 p)

theorem neg_ends (J : Time.Domain) (s : ℝ) : -s ∈ J.reflect.ends ↔ s ∈ J.ends := by
  constructor
  · rintro (⟨x,hx,he⟩|⟨x,hx,he⟩)
    · exact .inr ⟨J.negNeg x,(J.negNeg_mem_upperEnd x).mpr hx,
        (congrArg Neg.neg he).trans (neg_neg s)⟩
    · exact .inl ⟨J.negNeg x,(J.negNeg_mem_lowerEnd x).mpr hx,
        (congrArg Neg.neg he).trans (neg_neg s)⟩
  rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact .inr ⟨J.neg x,(J.neg_mem_upperEnd x).mpr hx,rfl⟩
  exact .inl ⟨J.neg x,(J.neg_mem_lowerEnd x).mpr hx,rfl⟩

theorem Ambient.reverse (h : Ambient I g T B t J) :
    Ambient I g (-T) B (-t) J.reflect where
  continuous := h.continuous.neg
  inside p := by simpa using h.inside p
  boundary p hp := h.boundary p ((neg_ends J (t p)).mp hp)
  increasing := by
    intro D γ hγ a ha b hb hab
    have hc : Curve I g T D.reflect (fun x => γ (-x)) := by simpa using hγ.reverse
    have he := h.increasing hc (D.neg ⟨b,hb⟩).property (D.neg ⟨a,ha⟩).property (neg_lt_neg hab)
    simpa only [Function.comp_apply,Time.Domain.neg_val,neg_neg,Pi.neg_apply] using neg_lt_neg he
  line := by
    intro p
    obtain ⟨l,he,ht,hc⟩ := h.line p
    refine ⟨fun x => l (-x),by simpa using he,fun s hs => ?_,hc.reverse⟩
    rw [Pi.neg_apply,ht _ hs,neg_neg]
  cauchy := by
    intro s hs
    apply Cauchy.of_future
    intro D γ hc hi
    have he := h.cauchy (-s) hs D γ (.inr ⟨hc,inextendible_reverse.mpr hi⟩)
    simpa only [Pi.neg_apply,neg_eq_iff_eq_neg] using he

omit [ChartedSpace H M] in
theorem Restricted.reverse (h : Restricted D A γ t) :
    Restricted D.reflect A.reflect (fun x => γ (-x)) (-t) where
  inside x hx := by simpa using h.inside (-x) hx
  lower := by
    rcases h.upper with ⟨x,hx,he⟩ | hn
    · left
      refine ⟨-x,⟨(D.neg ⟨x,hx.1⟩).property,fun y hy => neg_le.mpr (hx.2 (D.negNeg ⟨y,hy⟩).property)⟩,?_⟩
      rw [Pi.neg_apply,neg_neg,neg_ends]
      exact he
    right
    rintro ⟨p,hp,hl⟩
    apply hn
    refine ⟨p,by simpa using hp,?_⟩
    rw [← D.map_negNeg_atBot,tendsto_map'_iff]
    exact hl
  upper := by
    rcases h.lower with ⟨x,hx,he⟩ | hn
    · left
      refine ⟨-x,⟨(D.neg ⟨x,hx.1⟩).property,fun y hy => le_neg.mpr (hx.2 (D.negNeg ⟨y,hy⟩).property)⟩,?_⟩
      rw [Pi.neg_apply,neg_neg,neg_ends]
      exact he
    right
    rintro ⟨p,hp,hl⟩
    apply hn
    refine ⟨p,by simpa using hp,?_⟩
    rw [← D.map_negNeg_atTop,tendsto_map'_iff]
    exact hl

end Curvature.Causal
