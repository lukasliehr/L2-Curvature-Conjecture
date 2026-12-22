import Curvature.FIO.Gap.Form

/-!
# A uniform first-order form estimate

For the second assertion of `fio:gap`, a Cayley transform contracts
the original norm and the difference of the squared norms is the
square of a weighted norm. Both statements are used on each side.
-/

open Set
open scoped ComplexConjugate
noncomputable section

namespace Curvature.FIO.Gap

variable {X : Type*} {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {R c d : ℝ} {U S : X →L[ℂ] X} {V T : Y →L[ℂ] Y} {H : Form X Y}

def Cayley (U S : X →L[ℂ] X) (R : ℝ) : Prop :=
  ∃ ρ : ℝ, ρ ∈ Ico (0:ℝ) 1 ∧ ∀ x : X, ∃ u : X,
    (R:ℂ) • u + U u = x ∧ ‖(R:ℂ) • u - U u‖ ≤ ρ * ‖x‖ ∧
    4 * R * ‖S u‖ ^ 2 = ‖x‖ ^ 2 - ‖(R:ℂ) • u - U u‖ ^ 2

theorem difference (U : X →L[ℂ] X) (V : Y →L[ℂ] Y) (H : Form X Y) (R : ℝ)
    (u : X) (v : Y) :
    H ((R:ℂ) • u + U u) ((R:ℂ) • v + V v) - H ((R:ℂ) • u - U u) ((R:ℂ) • v - V v) =
      ((2*R:ℝ):ℂ) * L U V H u v := by
  simp only [map_add,map_sub,add_apply,sub_apply,real_left,real_right,L_apply,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

/-- Two-dimensional Cauchy–Schwarz, without division by either norm. -/
private theorem pair_bound {x y p q u v : ℝ}
    (hR : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 4 * R * u ^ 2 = x ^ 2 - p ^ 2) (hf : 4 * R * v ^ 2 = y ^ 2 - q ^ 2) :
    p*q + 4*R*u*v ≤ x*y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [mul_pow,show x^2 = p^2 + 4*R*u^2 by linarith,show y^2 = q^2 + 4*R*v^2 by linarith]
  have h := mul_nonneg (by positivity : 0 ≤ 4*R) (sq_nonneg (p*v-q*u))
  linarith only [h]

theorem weighted_norm (hR : 0 < R) (hU : Cayley U S R) (hV : Cayley V T R)
    (hc : 0 ≤ c) (h : ∀ x y, ‖L U V H x y‖ ≤ c * ‖S x‖ * ‖T y‖) :
    ‖H‖ ≤ c/2 := by
  obtain ⟨ρ,hρ,hu⟩ := hU
  obtain ⟨σ,hσ,hv⟩ := hV
  by_contra! hM
  have hp : ρ * σ < 1 := (mul_le_of_le_one_left hσ.1 hρ.2.le).trans_lt hσ.2
  have hD := sub_pos.mpr hM
  have hb : ‖H‖ ≤ c/2 + (‖H‖ - c/2) * (ρ * σ) := by
    refine H.opNorm_le_bound₂ (add_nonneg (by positivity)
      (mul_nonneg hD.le (mul_nonneg hρ.1 hσ.1))) fun x y => ?_
    obtain ⟨u,hx,hp₁,he⟩ := hu x
    obtain ⟨v,hy,hp₂,hf⟩ := hv y
    let p := (R:ℂ) • u - U u
    let q := (R:ℂ) • v - V v
    have hh := difference U V H R u v
    rw [hx,hy,sub_eq_iff_eq_add] at hh
    have hxy : ‖p‖ * ‖q‖ + 4*R*‖S u‖*‖T v‖ ≤ ‖x‖ * ‖y‖ :=
      pair_bound hR (norm_nonneg _) (norm_nonneg _) he hf
    have hpq : ‖p‖ * ‖q‖ ≤ ρ * ‖x‖ * (σ * ‖y‖) :=
      mul_le_mul hp₁ hp₂ (norm_nonneg _) ((norm_nonneg _).trans hp₁)
    rw [hh]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h u v) (by positivity))
      (H.le_opNorm₂ p q)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ c/2),
      mul_le_mul_of_nonneg_left hpq hD.le]
  linarith only [hb,mul_lt_mul_of_pos_left hp hD]

theorem weighted (hR : 0 < R) (hU : Cayley U S R) (hV : Cayley V T R)
    (hc : 0 ≤ c) (h : ∀ x y, ‖L U V H x y‖ ≤ c * ‖S x‖ * ‖T y‖)
    (x : X) (y : Y) : ‖H x y‖ ≤ c/2 * ‖x‖ * ‖y‖ :=
  H.le_of_opNorm₂_le_of_le (weighted_norm hR hU hV hc h) le_rfl le_rfl

/-- The inverse roots intertwine both first-order terms, so that
the root-weighted estimate applies twice. -/
theorem twice (hR : 0 < R) (hU : Cayley U S R) (hV : Cayley V T R)
    (I : X →L[ℂ] X) (J : Y →L[ℂ] Y)
    (hI : ∀ x, I (S x) = x) (hJ : ∀ y, J (T y) = y)
    (hUI : ∀ x, U (I x) = S x) (hVJ : ∀ y, V (J y) = T y)
    (hIU : ∀ x, I (U x) = S x) (hJV : ∀ y, J (V y) = T y)
    (hd : 0 ≤ d)
    (h : ∀ x y, ‖L U V (L U V H) x y‖ ≤ d * ‖U x‖ * ‖V y‖)
    (x : X) (y : Y) : ‖H x y‖ ≤ d/4 * ‖x‖ * ‖y‖ := by
  let K : Form X Y := (((L U V H).comp I).flip.comp J).flip
  have hk (u : X) (v : Y) : ‖L U V K u v‖ ≤ d * ‖S u‖ * ‖T v‖ := by
    have he : L U V K u v = L U V (L U V H) (I u) (J v) := by
      change L U V H (I (U u)) (J v) + L U V H (I u) (J (V v)) =
        L U V H (U (I u)) (J v) + L U V H (I u) (V (J v))
      rw [hUI,hVJ,hIU,hJV]
    rw [he,← hUI,← hVJ]
    exact h _ _
  have hw (u : X) (v : Y) : ‖L U V H u v‖ ≤ d/2 * ‖S u‖ * ‖T v‖ := by
    have he := weighted hR hU hV hd hk (S u) (T v)
    change ‖L U V H (I (S u)) (J (T v))‖ ≤ _ at he
    rwa [hI,hJ] at he
  rw [show d/4 = d/2/2 by ring]
  exact weighted hR hU hV (by positivity) hw x y

end Curvature.FIO.Gap
