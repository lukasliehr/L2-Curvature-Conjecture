import Curvature.Parabolic.Composition.Gamma

/-!
# Compact control of the spatial suprema

On the open exterior every spatially differentiated coefficient
is still independent of the base point. The derivative words
are controlled on one compact product, at each fixed jet radius.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : X × Z → E} {y₀ y₁ : X} {r ρ A : ℝ} {m n : ℕ}

def core (y₀ y₁ : X) (r : ℝ) := closedBall y₀ r ∪ {y₁}

theorem core_compact (y₀ y₁ : X) (r : ℝ) : IsCompact (core y₀ y₁ r) :=
  (isCompact_closedBall _ _).union isCompact_singleton

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Exterior.reduce (h : Exterior G y₀ y₁ r) (y : X) :
    ∃ x ∈ core y₀ y₁ r, ∀ z, G (y,z) = G (x,z) := by
  by_cases hy : r < ‖y-y₀‖
  · exact ⟨y₁,Or.inr rfl,h y hy⟩
  exact ⟨y,Or.inl (mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (le_of_not_gt hy))),fun _ => rfl⟩

theorem Exterior.all (h : Exterior G y₀ y₁ r) (hG : ContDiff ℝ ∞ G)
    (he : r < ‖y₁-y₀‖) (l : List (X × Z)) :
    ContDiff ℝ ∞ (directional l G) ∧ Exterior (directional l G) y₀ y₁ r := by
  induction l with
  | nil => exact ⟨hG,h⟩
  | cons a l ih =>
    rw [directional]
    refine ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
    intro y hy z
    have hh := DFunLike.congr_fun ((ih.2.eventual hy z).fderiv_eq (𝕜 := ℝ)) a
    have hv := DFunLike.congr_fun ((ih.2.eventual he z).fderiv_eq (𝕜 := ℝ)) a
    have hd (x : X) := ((ih.1.differentiable (by simp) _).hasFDerivAt.comp (x,z)
      ((hasFDerivAt_const (𝕜 := ℝ) y₁ (x,z)).prodMk (hasFDerivAt_snd (𝕜 := ℝ)))).fderiv
    exact (hh.trans (DFunLike.congr_fun (hd y) a)).trans
      (hv.trans (DFunLike.congr_fun (hd y₁) a)).symm

theorem Exterior.bounded (h : Exterior G y₀ y₁ r) (hG : ContDiff ℝ ∞ G) (ρ : ℝ) :
    ∃ A : ℝ, ∀ y z, ‖z‖ ≤ ρ → ‖G (y,z)‖ ≤ A := by
  obtain ⟨A,hA⟩ := ((core_compact y₀ y₁ r).prod (isCompact_closedBall (0:Z) ρ)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  refine ⟨A,fun y z hz => ?_⟩
  obtain ⟨x,hx,he⟩ := h.reduce y
  rw [he z]
  exact hA (x,z) ⟨hx,mem_closedBall_zero_iff.mpr hz⟩

theorem gamma_lt_top (hG : ContDiff ℝ ∞ G) (h : Exterior G y₀ y₁ r)
    (he : r < ‖y₁-y₀‖) (n : ℕ) (ρ : ℝ) : Γ G n ρ < ⊤ := by
  rw [Γ,ENNReal.sum_lt_top]
  intro a _
  rw [ENNReal.sum_lt_top]
  intro b _
  obtain ⟨hs,hx⟩ := h.all hG he (axes a b)
  obtain ⟨A,hA⟩ := hx.bounded hs ρ
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := A))
  exact iSup_le fun y => iSup₂_le fun z hz => (ofReal_norm _).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hA y z hz))

theorem bound_gamma (hG : ContDiff ℝ ∞ G) (h : Exterior G y₀ y₁ r)
    (he : r < ‖y₁-y₀‖) (n : ℕ) (ρ : ℝ) :
    Bound G n ρ (Γ G n ρ).toReal :=
  bound_of_gamma hG (ENNReal.ofReal_toReal (gamma_lt_top hG h he n ρ).ne).ge
    ENNReal.toReal_nonneg

theorem Exterior.increase (h : Exterior G y₀ y₁ r) (hG : ContDiff ℝ ∞ G)
    (hh : ∀ y z, ‖z‖ ≤ ρ → ‖G (y,z)‖ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ' in 𝓝 ρ, ∀ y z, ‖z‖ ≤ ρ' → ‖G (y,z)‖ ≤ A+ε := by
  let B := core y₀ y₁ r ×ˢ closedBall (0:Z) (ρ+1)
  have hc : IsCompact B := (core_compact ..).prod (isCompact_closedBall ..)
  let W := {p : ℝ × (X × Z) | p.1 < ‖p.2.2‖ ∨ ‖G p.2‖ < A+ε}
  have hw : IsOpen W :=
    (isOpen_lt continuous_fst continuous_snd.snd.norm).union
      (isOpen_lt (hG.continuous.comp continuous_snd).norm continuous_const)
  have hu : ({ρ} : Set ℝ) ×ˢ B ⊆ W := by
    rintro ⟨_,x,z⟩ ⟨rfl,_⟩
    exact or_iff_not_imp_left.mpr fun hn => (hh x z (not_lt.mp hn)).trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨U,V,hU,_,hm,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hc hw hu
  filter_upwards [hU.mem_nhds (hm rfl),gt_mem_nhds (lt_add_one ρ)] with ρ' hρ hr'
  intro y z hz
  obtain ⟨x,hx,hx'⟩ := h.reduce y
  rw [hx' z]
  have hB : (x,z) ∈ B := ⟨hx,mem_closedBall_zero_iff.mpr (hz.trans hr'.le)⟩
  have he : ρ' < ‖z‖ ∨ ‖G (x,z)‖ < A+ε := hsub (a := (ρ',x,z)) ⟨hρ,hv hB⟩
  exact (he.resolve_left hz.not_gt).le

theorem Bound.increase (hb : Bound G n ρ A) (hG : ContDiff ℝ ∞ G) (h : Exterior G y₀ y₁ r)
    (he : r < ‖y₁-y₀‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ' in 𝓝 ρ, Bound G n ρ' (A+ε) := by
  have hu (k : Fin (n+1)) (l : Fin k.val → Slot) :
      ∀ᶠ ρ' in 𝓝 ρ, ∀ y z, ‖z‖ ≤ ρ' →
        ‖directional ((List.ofFn l).map dir) G (y,z)‖ ≤ A+ε := by
    obtain ⟨hc,hx⟩ := h.all hG he ((List.ofFn l).map dir)
    exact hx.increase hc (hb _ (by simpa using Nat.le_of_lt_succ k.isLt)) hε
  filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (hu k)] with ρ' hh
  intro l hl
  have hu' := hh ⟨l.length,Nat.lt_succ_of_le hl⟩ l.get
  simpa only [List.ofFn_get] using hu'

end Curvature.Parabolic.Composition
