import Curvature.Aggregation.Caps

/-!
# The comparison constants and the margins of the aperture

For the definitions `st:angular:choices` and `st:angular:single`. The section bound `K_f ≥ 1`, the
chord constant `K_ch ≥ K_f` and the base `A ≥ K_ch` are fixed before the aperture `c_*`, and the
separation threshold `r_*` is kept. The aperture satisfies `c_* ≤ (128K_ch²)⁻¹` and the margin of
the coefficients of degree four. Both hold for every sufficiently small `c_*`.
-/

open Set
noncomputable section

namespace Curvature.Aggregation

/-- The numerical conditions of field (3) on the constants `K_f`, `K_ch`, `A` and the aperture. -/
structure Margins (κ : CapConstants) (Kf Kch A : ℝ) : Prop where
  one_le : 1 ≤ Kf
  chord : Kf ≤ Kch
  base : Kch ≤ A
  /-- `c_* ≤ (128K_ch²)⁻¹`. -/
  small : κ.c ≤ (128 * Kch ^ 2)⁻¹
  /-- `6(2max(1,A,K_ch))c_*/r_* ≤ (100K_ch³)⁻¹`. -/
  degree : 6 * (2 * max 1 (max A Kch)) * κ.c / κ.r ≤ (100 * Kch ^ 3)⁻¹

namespace Margins

variable {κ κ' : CapConstants} {Kf Kch A : ℝ}

/-- The ranges `0 < c_* ≤ 1/8`, `r_* ≥ 1` and `K_ch, A ≥ 1`. -/
theorem ranges (h : Margins κ Kf Kch A) :
    κ.c ∈ Ioc (0:ℝ) (1/8) ∧ 1 ≤ κ.r ∧ 1 ≤ Kch ∧ 1 ≤ A :=
  ⟨κ.c_mem,κ.one_le_r,h.one_le.trans h.chord,(h.one_le.trans h.chord).trans h.base⟩

/-- A smaller aperture at the same separation threshold is allowed. -/
theorem anti (h : Margins κ Kf Kch A) (hr : κ'.r = κ.r) (hc : κ'.c ≤ κ.c) :
    Margins κ' Kf Kch A where
  one_le := h.one_le
  chord := h.chord
  base := h.base
  small := hc.trans h.small
  degree := by
    have h1 := zero_lt_one.trans_le κ.one_le_r
    have h2 : (0:ℝ) < max 1 (max A Kch) := lt_max_of_lt_left one_pos
    refine le_trans ?_ h.degree
    rw [hr]
    gcongr

/-- After the constants `K_f ≤ K_ch ≤ A` and `r_*` every sufficiently small aperture satisfies both
margins, also below a given positive bound `c₁`. -/
theorem exists_aperture {r c₁ : ℝ} (hf : 1 ≤ Kf) (hc : Kf ≤ Kch) (hA : Kch ≤ A) (hr : 1 ≤ r)
    (h₁ : 0 < c₁) : ∃ c₂ ∈ Ioc (0:ℝ) (1/8), c₂ ≤ c₁ ∧
      ∀ κ : CapConstants, κ.r = r → κ.c ≤ c₂ → Margins κ Kf Kch A := by
  have hK : 0 < Kch := zero_lt_one.trans_le (hf.trans hc)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let m := max 1 (max A Kch)
  have hm : 0 < m := lt_max_of_lt_left one_pos
  let c₂ := min (min (1/8) c₁) (min (128 * Kch ^ 2)⁻¹ ((100 * Kch ^ 3)⁻¹ * r / (12 * m)))
  have h₂ : 0 < c₂ := lt_min (lt_min (by norm_num) h₁) (lt_min (by positivity) (by positivity))
  have h₃ : c₂ ≤ (100 * Kch ^ 3)⁻¹ * r / (12 * m) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₂,⟨h₂,(min_le_left _ _).trans (min_le_left _ _)⟩,
    (min_le_left _ _).trans (min_le_right _ _),fun κ hκ hle =>
      ⟨hf,hc,hA,hle.trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩⟩
  rw [hκ,div_le_iff₀ hr₀]
  calc 6 * (2 * m) * κ.c ≤ 6 * (2 * m) * ((100 * Kch ^ 3)⁻¹ * r / (12 * m)) := by
        have h₄ := hle.trans h₃
        gcongr
    _ = (100 * Kch ^ 3)⁻¹ * r := by field_simp; ring

end Margins
end Curvature.Aggregation
