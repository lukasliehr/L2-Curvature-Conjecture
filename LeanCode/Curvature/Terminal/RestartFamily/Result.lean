import Curvature.Terminal.Collar.Result
import Curvature.Terminal.RestartFamily.Supply

/-!
# One restart past the supremum of the old times

Lemma `st:fd208-1:restart-family`. A nonempty bounded set of positive endpoints is given, and at
each endpoint `e` a smooth admissible development of one datum on `[0,e)` or `[0,e]`, with common
bounds of the second form and of all intrinsic sizes on the full leaves before `e`. One witness is
chosen at each endpoint before the order of the bounds. The pulled back leaf data have a common
supply of width `a`. For the supremum `b` of the endpoints and `Δ = min(b/2,a/4)` the supply at the
time `b-Δ` of one witness continues that witness to `[0,b+2Δ]`. The supremum need not be attained,
and no value of an old development at its endpoint is used.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.RestartFamily

open ClassicalLapse (EndData)
open Harmonic (X)
open Propagation (CutDevelopment)
open Restart (Realized)
open Restart.GraphSlab (lengthSup)
open Weighted (MemWeighted exterior)

universe u v₁ v₂ w z

variable {D : MaximalData.{u}}

/-- The cut of a closed development with bounds of every order has one weighted continuous end
atlas on the whole closed interval, with compact core. -/
theorem cutTo_atlas (H : EndData D)
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k))
    {b c : ℝ} (P : CutDevelopment.{u,w} D c) (hb : 0 < b) (hc : b ≤ c) {κ : ℝ} (hκ : 0 ≤ κ)
    {A : ℕ → ℝ} (hA : ∀ q, 0 ≤ A q)
    (hP : ∀ v : P.J, v.val < b → lengthSup (P.dev.datum v) ≤ ENNReal.ofReal κ ∧
      ∀ q, (P.dev.datum v).P q ≤ ENNReal.ofReal (A q)) :
    ∃ E : (cutTo P hb hc).dev.space.EndAtlas univ, IsCompact E.core ∧ E.WeightedContinuous := by
  let Q := cutTo P hb hc
  have h (v : Q.J) (hv : v.val < b) : lengthSup (Q.dev.datum v) ≤ ENNReal.ofReal κ ∧
      ∀ q, (Q.dev.datum v).P q ≤ ENNReal.ofReal (A q) := by
    obtain ⟨r,hr,h₁,h₂⟩ := cutTo_sizes P hb hc v
    obtain ⟨h₃,h₄⟩ := hP r (hr.trans_lt hv)
    exact ⟨h₁.trans_le h₃,fun q => (h₂ q).trans_le (h₄ q)⟩
  obtain ⟨-,E,hE⟩ := Q.dev.closed_end_atlas Q.clock H hω hσ hb Q.carrier hκ hA
    (fun s hs => (Restart.label_norm Q.dev s).trans_le (h s hs).1)
    (fun s hs q => (Restart.label_size Q.dev s q).trans_le ((h s hs).2 q))
  refine ⟨E,?_,hE⟩
  have hc := E.compact univ Subset.rfl ordConnected_univ Q.compact
  rwa [preimage_univ,inter_univ] at hc

/-- **One restart past the supremum of the old times.** The bounds of the hypothesis concern the
full leaves strictly before each endpoint. The conclusion gives one witness at each endpoint, the
common supply of its leaf data in the original labels and, for `Δ = min(b/2,a/4)`, a development on
`[0,b+2Δ]` in an arbitrary universe with bounds of the same types on all leaves. -/
theorem restart_family (H : EndData D)
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k))
    {𝓓 : Set ℝ} (h₀ : 𝓓 ⊆ Ioi 0) (hn : 𝓓.Nonempty) (hb : BddAbove 𝓓)
    {κ : ℝ} (hκ : 0 ≤ κ) {A : ℕ → ℝ} (hA : ∀ q, 0 ≤ A q)
    (hW : ∀ e ∈ 𝓓, ∃ W : Witness.{u,v₁,v₂,w} D e, W.Bounded κ A) :
    ∃ (W : ∀ e : 𝓓, Witness.{u,v₁,v₂,w} D e) (a : ℝ) (B : ℕ → ℝ),
      (∀ e, (W e).Bounded κ A) ∧ 0 < a ∧ (∀ q, 0 ≤ B q) ∧
      (∀ (e : 𝓓) (s : (W e).J), s.val < e → Realized ((W e).dev.labelledDatum s) a B) ∧
      ∀ Δ, Δ = min (sSup 𝓓/2) (a/4) → 0 < Δ ∧
        ∃ (P : CutDevelopment.{u,z} D (sSup 𝓓+2*Δ)) (κ' : ℝ) (A' : ℕ → ℝ),
          0 ≤ κ' ∧ (∀ q, 0 ≤ A' q) ∧
          (∀ v : P.J, lengthSup (P.dev.datum v) ≤ ENNReal.ofReal κ' ∧
            ∀ q, (P.dev.datum v).P q ≤ ENNReal.ofReal (A' q)) ∧
          ∃ (h₁ : 0 < sSup 𝓓) (h₂ : sSup 𝓓 ≤ sSup 𝓓+2*Δ)
            (E : (cutTo P h₁ h₂).dev.space.EndAtlas univ),
              IsCompact E.core ∧ E.WeightedContinuous := by
  choose W hW using fun e : 𝓓 => hW e e.property
  obtain ⟨a,B,ha,hB,h⟩ := common_supply H hω hσ h₀ (fun e he => le_csSup hb he) hκ hA hW
  refine ⟨W,a,B,hW,ha,hB,h,?_⟩
  rintro Δ hΔ
  obtain ⟨e₀,he₀⟩ := hn
  have hb₀ : 0 < sSup 𝓓 := (h₀ he₀).trans_le (le_csSup hb he₀)
  have hΔ₀ : 0 < Δ := by rw [hΔ]; positivity
  have hΔ₁ : Δ ≤ sSup 𝓓/2 := hΔ.trans_le (min_le_left _ _)
  have hΔ₂ : Δ ≤ a/4 := hΔ.trans_le (min_le_right _ _)
  obtain ⟨e,he,hs⟩ := exists_lt_of_lt_csSup ⟨e₀,he₀⟩ (sub_lt_self (sSup 𝓓) hΔ₀)
  have heb : e ≤ sSup 𝓓 := le_csSup hb he
  let e' : 𝓓 := ⟨e,he⟩
  let s : (W e').J := ⟨sSup 𝓓-Δ,(W e').before ⟨by linarith,hs⟩⟩
  obtain ⟨P',-,-,hP'⟩ := h e' s hs
  obtain ⟨P,h₁,h₂⟩ := Collar.attach_collar.{u,z} (W e').dev (W e').clock (W e').admissible
    (W e').carrier s (show 0 < sSup 𝓓-Δ by linarith) hs (a := a) (c := sSup 𝓓+2*Δ)
    (by linarith) (show sSup 𝓓+2*Δ < sSup 𝓓-Δ+a by linarith) P'.carrier P'.dev P'.clock
    P'.admissible fun r _ => (le_add_self.trans (hP' r 1)).trans_lt ENNReal.ofReal_lt_top
  have hbound (v : P.J) : lengthSup (P.dev.datum v) ≤ ENNReal.ofReal (max κ (B 0)) ∧
      ∀ q, (P.dev.datum v).P q ≤ ENNReal.ofReal (max (A q) (B q)) := by
    rcases lt_or_ge v.val e with hv|hv
    · obtain ⟨r,φ,hr,-,hm,hk⟩ := h₁ v hv
      obtain ⟨hl,hp⟩ := sizes_eq (W e').dev P v r φ hm hk
      obtain ⟨h₃,h₄⟩ := hW e' r (hr.trans_lt hv)
      exact ⟨hl.trans_le (h₃.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))),
        fun q => (hp q).trans_le ((h₄ q).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))⟩
    · obtain ⟨r,φ,-,-,hm,hk⟩ := h₂ v (hs.trans_le hv)
      obtain ⟨hl,hp⟩ := sizes_eq (D₀ := (W e').dev.labelledDatum s) P'.dev P v r φ hm hk
      exact ⟨hl.trans_le ((le_self_add.trans (hP' r 0)).trans
          (ENNReal.ofReal_le_ofReal (le_max_right _ _))),
        fun q => (hp q).trans_le ((le_add_self.trans (hP' r q)).trans
          (ENNReal.ofReal_le_ofReal (le_max_right _ _)))⟩
  have hκ' : 0 ≤ max κ (B 0) := hκ.trans (le_max_left _ _)
  have hA' (q : ℕ) : 0 ≤ max (A q) (B q) := (hA q).trans (le_max_left _ _)
  exact ⟨hΔ₀,P,max κ (B 0),fun q => max (A q) (B q),hκ',hA',hbound,hb₀,by linarith,
    cutTo_atlas H hω hσ P hb₀ (by linarith) hκ' hA' fun v _ => hbound v⟩

/-- The continued development alone: its interval passes the supremum of the endpoints by at most
the supremum itself, and its cut at the supremum has the end atlas. -/
theorem continued (H : EndData D)
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k))
    {𝓓 : Set ℝ} (h₀ : 𝓓 ⊆ Ioi 0) (hn : 𝓓.Nonempty) (hb : BddAbove 𝓓)
    {κ : ℝ} (hκ : 0 ≤ κ) {A : ℕ → ℝ} (hA : ∀ q, 0 ≤ A q)
    (hW : ∀ e ∈ 𝓓, ∃ W : Witness.{u,v₁,v₂,w} D e, W.Bounded κ A) :
    ∃ (Δ : ℝ) (P : CutDevelopment.{u,z} D (sSup 𝓓+2*Δ)) (κ' : ℝ) (A' : ℕ → ℝ),
      0 < Δ ∧ Δ ≤ sSup 𝓓/2 ∧ 0 ≤ κ' ∧ (∀ q, 0 ≤ A' q) ∧
      (∀ v : P.J, lengthSup (P.dev.datum v) ≤ ENNReal.ofReal κ' ∧
        ∀ q, (P.dev.datum v).P q ≤ ENNReal.ofReal (A' q)) ∧
      ∃ (h₁ : 0 < sSup 𝓓) (h₂ : sSup 𝓓 ≤ sSup 𝓓+2*Δ)
        (E : (cutTo P h₁ h₂).dev.space.EndAtlas univ),
          IsCompact E.core ∧ E.WeightedContinuous := by
  obtain ⟨W,a,B,-,-,-,-,h⟩ := restart_family.{u,v₁,v₂,w,z} H hω hσ h₀ hn hb hκ hA hW
  obtain ⟨hΔ,P,κ',A',hκ',hA',hP,hE⟩ := h _ rfl
  exact ⟨_,P,κ',A',hΔ,min_le_left _ _,hκ',hA',hP,hE⟩

end Curvature.Terminal.RestartFamily
