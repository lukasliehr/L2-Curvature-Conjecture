import Curvature.Coulomb.Restart.Commutator

/-!
# The remainder of the gauged flux

For Lemma `st:coulomb-restart:remainder`. For a bilinear map `β` with `|β(a,b)| ≤ c|a||b|` the
flux `B(v,Γ) = C(v)Γ + (M(v)-I)dv` is a smooth map of `X × H¹` into `H¹`. In the intrinsic norms
of a leaf the operators `C(v)` and `M(v)` are Lipschitz with constant `Le^L` on the unit ball, by
the comparison of power series in the Banach algebra for the intrinsic norm. This gives both
estimates of `B(v,Γ) - Γ`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Elliptic (H1 Form L2Field)
open Elliptic.Gauge (series Dominated expCoeff meanCoeff expCoeff_dominated meanCoeff_dominated
  series_hasSum series_sub_le series_smooth)
open Window (EquivalentNorm)

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {c : ℕ → ℝ}

theorem series_zero (hc : Dominated c) (h : c 0 = 1) : series c (0 : E →L[ℝ] E) = 1 := by
  refine (series_hasSum hc (0 : E →L[ℝ] E)).unique ?_
  have h₁ := hasSum_single (f := fun n => c n • (0 : E →L[ℝ] E) ^ n) 0 fun n hn => by
    rw [zero_pow hn, smul_zero]
  rwa [pow_zero, h, one_smul] at h₁

variable (N : EquivalentNorm E)

theorem series_conj (hc : Dominated c) (T : E →L[ℝ] E) (x : N.Space) :
    N.equiv (series c (N.conj N T) x) = series c T (N.equiv x) :=
  series_intertwine hc (N.conj N T) T (N.equiv : N.Space →L[ℝ] E) (N.conj_apply N T) x

/-- The difference of two power series in an equivalent norm. -/
theorem series_sub_size (hc : Dominated c) {T T' : E →L[ℝ] E} {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (h : ∀ x, N.size (T x) ≤ L * N.size x) (h' : ∀ x, N.size (T' x) ≤ L * N.size x)
    (hs : ∀ x, N.size (T x - T' x) ≤ d * N.size x) (x : E) :
    N.size (series c T x - series c T' x) ≤ Real.exp L * d * N.size x := by
  have e : N.conj N T - N.conj N T' = N.conj N (T - T') := ContinuousLinearMap.ext fun y => rfl
  have b : ‖N.conj N T - N.conj N T'‖ ≤ d := by
    rw [e]
    exact N.conj_norm_le N hd hs
  have s := (series_sub_le hc (N.conj_norm_le N hL h) (N.conj_norm_le N hL h')).trans
    (mul_le_mul_of_nonneg_left b (Real.exp_pos L).le)
  have k := (series c (N.conj N T) - series c (N.conj N T')).le_opNorm (N.equiv.symm x)
  rw [N.norm_eq, N.norm_equiv_symm] at k
  have i : N.equiv ((series c (N.conj N T) - series c (N.conj N T')) (N.equiv.symm x)) =
      series c T x - series c T' x := by
    rw [_root_.sub_apply, map_sub, series_conj N hc, series_conj N hc,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [i] at k
  exact k.trans (mul_le_mul_of_nonneg_right s (N.nonneg x))

end Series

section Abstract

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [CompleteSpace Q] (A : P →L[ℝ] Q →L[ℝ] Q) (D : P →L[ℝ] Q)

/-- The flux `C(v)Γ + (M(v) - I)Dv` for a bounded family of operators `A(v)`. -/
def seriesFlux (v : P) (Γ : Q) : Q :=
  series expCoeff (A v) Γ + (series meanCoeff (A v) (D v) - D v)

theorem seriesFlux_smooth : ContDiff ℝ ∞ fun p : P × Q => seriesFlux A D p.1 p.2 := by
  have hd : ContDiff ℝ ∞ fun p : P × Q => D p.1 := D.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun p : P × Q => A p.1 := A.contDiff.comp contDiff_fst
  exact (((series_smooth expCoeff_dominated).comp ha).clm_apply contDiff_snd).add
    ((((series_smooth meanCoeff_dominated).comp ha).clm_apply hd).sub hd)

theorem seriesFlux_remainder (Γ : Q) (φ : P) : seriesFlux A D φ Γ - Γ =
    (series expCoeff (A φ) Γ - series expCoeff (A 0) Γ) +
      (series meanCoeff (A φ) (D φ) - series meanCoeff (A 0) (D φ)) := by
  rw [map_zero, series_zero expCoeff_dominated (by simp [expCoeff]),
    series_zero meanCoeff_dominated (by simp [meanCoeff]), seriesFlux]
  change _ = (series expCoeff (A φ) Γ - Γ) + (series meanCoeff (A φ) (D φ) - D φ)
  abel

theorem seriesFlux_sub (Γ : Q) (φ ψ : P) : seriesFlux A D φ Γ - seriesFlux A D ψ Γ =
    (series expCoeff (A φ) Γ - series expCoeff (A ψ) Γ) +
      ((series meanCoeff (A φ) (D φ) - series meanCoeff (A ψ) (D φ)) +
        (series meanCoeff (A ψ) (D (φ - ψ)) - series meanCoeff (A 0) (D (φ - ψ)))) := by
  rw [map_zero, series_zero meanCoeff_dominated (by simp [meanCoeff]), seriesFlux, seriesFlux,
    map_sub, map_sub]
  change _ = (series expCoeff (A φ) Γ - series expCoeff (A ψ) Γ) +
    ((series meanCoeff (A φ) (D φ) - series meanCoeff (A ψ) (D φ)) +
      (series meanCoeff (A ψ) (D φ) - series meanCoeff (A ψ) (D ψ) - (D φ - D ψ)))
  abel

variable {A D} {NP : EquivalentNorm P} {NQ : EquivalentNorm Q} {L : ℝ} (hL : 0 ≤ L)
  (hA : ∀ v F, NQ.size (A v F) ≤ L * NP.size v * NQ.size F)

include hL hA

/-- The difference of the power series of the action on the unit ball. -/
theorem action_series_sub {q : ℕ → ℝ} (hq : Dominated q) {φ ψ : P} (hφ : NP.size φ ≤ 1)
    (hψ : NP.size ψ ≤ 1) (F : Q) :
    NQ.size (series q (A φ) F - series q (A ψ) F) ≤
      Real.exp L * (L * NP.size (φ - ψ)) * NQ.size F := by
  have hb {v : P} (hv : NP.size v ≤ 1) (F : Q) : NQ.size (A v F) ≤ L * NQ.size F :=
    (hA v F).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL hv) (NQ.nonneg F))
  refine series_sub_size NQ hq hL (mul_nonneg hL (NP.nonneg _)) (hb hφ) (hb hψ) (fun F => ?_) F
  have h := hA (φ - ψ) F
  rw [map_sub] at h
  exact h

theorem series_sub_zero {q : ℕ → ℝ} (hq : Dominated q) {φ : P} (hφ : NP.size φ ≤ 1) (F : Q) :
    NQ.size (series q (A φ) F - series q (A 0) F) ≤
      Real.exp L * (L * NP.size φ) * NQ.size F := by
  have h := action_series_sub hL hA hq hφ (NP.zero.trans_le zero_le_one) F
  rwa [sub_zero] at h

variable (hD : ∀ v, NQ.size (D v) = NP.size v)

include hD

/-- The size of the remainder on the unit ball. -/
theorem seriesFlux_size (Γ : Q) {φ : P} (hφ : NP.size φ ≤ 1) :
    NQ.size (seriesFlux A D φ Γ - Γ) ≤
      (1 + L * Real.exp L) * (NQ.size Γ * NP.size φ + NP.size φ ^ 2) := by
  have h₁ := series_sub_zero hL hA expCoeff_dominated hφ Γ
  have h₂ := series_sub_zero hL hA meanCoeff_dominated hφ (D φ)
  rw [hD] at h₂
  have h₃ := NQ.add_le (series expCoeff (A φ) Γ - series expCoeff (A 0) Γ)
    (series meanCoeff (A φ) (D φ) - series meanCoeff (A 0) (D φ))
  rw [seriesFlux_remainder]
  have g₀ := NQ.nonneg Γ
  have p₀ := NP.nonneg φ
  have h₄ : 0 ≤ NQ.size Γ * NP.size φ + NP.size φ ^ 2 := by positivity
  linarith

/-- The Lipschitz estimate of the remainder on the unit ball. -/
theorem seriesFlux_lipschitz (Γ : Q) {φ ψ : P} (hφ : NP.size φ ≤ 1) (hψ : NP.size ψ ≤ 1) :
    NQ.size (seriesFlux A D φ Γ - seriesFlux A D ψ Γ) ≤
      (1 + L * Real.exp L) * (NQ.size Γ + NP.size φ + NP.size ψ) * NP.size (φ - ψ) := by
  have h₁ := action_series_sub hL hA expCoeff_dominated hφ hψ Γ
  have h₂ := action_series_sub hL hA meanCoeff_dominated hφ hψ (D φ)
  have h₃ := series_sub_zero hL hA meanCoeff_dominated hψ (D (φ - ψ))
  rw [hD] at h₂ h₃
  have h₄ := NQ.add_le (series meanCoeff (A φ) (D φ) - series meanCoeff (A ψ) (D φ))
    (series meanCoeff (A ψ) (D (φ - ψ)) - series meanCoeff (A 0) (D (φ - ψ)))
  have h₅ := NQ.add_le (series expCoeff (A φ) Γ - series expCoeff (A ψ) Γ)
    ((series meanCoeff (A φ) (D φ) - series meanCoeff (A ψ) (D φ)) +
      (series meanCoeff (A ψ) (D (φ - ψ)) - series meanCoeff (A 0) (D (φ - ψ))))
  rw [seriesFlux_sub]
  have g₀ := NQ.nonneg Γ
  have p₀ := NP.nonneg φ
  have q₀ := NP.nonneg ψ
  have d₀ := NP.nonneg (φ - ψ)
  have h₆ : 0 ≤ (NQ.size Γ + NP.size φ + NP.size ψ) * NP.size (φ - ψ) := by positivity
  linarith

end Abstract

/-- The norm of the action, `c (4C^{3/2} + (1+C)²)`. -/
def actionRate (c C : ℝ) : ℝ := c * (supConstant C + (1 + C) ^ 2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (β : Bilinear V V V)

/-- The flux `B(v,Γ) = C(v)Γ + (M(v) - I)dv`. -/
def gaugeFlux (v : Elliptic.X ℝ V) (Γ : H1 ℝ (Form V)) : H1 ℝ (Form V) :=
  conjugation β v Γ + (average β v (dX V v) - dX V v)

theorem gaugeFlux_eq (v : Elliptic.X ℝ V) (Γ : H1 ℝ (Form V)) :
    gaugeFlux β v Γ = seriesFlux (action β) (dX V).toContinuousLinearMap v Γ := rfl

/-- The flux is a smooth map in the coordinate norms. -/
theorem gaugeFlux_smooth :
    ContDiff ℝ ∞ fun p : Elliptic.X ℝ V × H1 ℝ (Form V) => gaugeFlux β p.1 p.2 :=
  seriesFlux_smooth (P := Elliptic.X ℝ V) (Q := H1 ℝ (Form V)) (action β)
    (dX V).toContinuousLinearMap

/-- The remainder `B(v,Γ) - Γ`. -/
def gaugeRemainder (Γ : H1 ℝ (Form V)) (v : Elliptic.X ℝ V) : H1 ℝ (Form V) :=
  gaugeFlux β v Γ - Γ

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) {β} {c : ℝ}

include S in
theorem actionRate_nonneg (hc : 0 ≤ c) : 0 ≤ actionRate c C_S :=
  mul_nonneg hc (add_nonneg (supConstant_nonneg S.sobolev.1) (sq_nonneg _))

variable (hc : 0 ≤ c) (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖)

include hc hβ

/-- The size of the remainder on the unit ball. -/
theorem remainder_size (Γ : H1 ℝ (Form V)) {φ : Elliptic.X ℝ V} (hφ : (S.normX V).size φ ≤ 1) :
    (S.normH V).size (gaugeRemainder β Γ φ) ≤
      (1 + actionRate c C_S * Real.exp (actionRate c C_S)) *
        ((S.normH V).size Γ * (S.normX V).size φ + (S.normX V).size φ ^ 2) :=
  seriesFlux_size (P := Elliptic.X ℝ V) (Q := H1 ℝ (Form V)) (A := action β)
    (D := (dX V).toContinuousLinearMap) (NP := S.normX V) (NQ := S.normH V)
    (S.actionRate_nonneg hc) (S.action_size hc hβ) S.normX_dX Γ hφ

/-- The Lipschitz estimate of the remainder on the unit ball. -/
theorem remainder_lipschitz (Γ : H1 ℝ (Form V)) {φ ψ : Elliptic.X ℝ V}
    (hφ : (S.normX V).size φ ≤ 1) (hψ : (S.normX V).size ψ ≤ 1) :
    (S.normH V).size (gaugeRemainder β Γ φ - gaugeRemainder β Γ ψ) ≤
      (1 + actionRate c C_S * Real.exp (actionRate c C_S)) *
        ((S.normH V).size Γ + (S.normX V).size φ + (S.normX V).size ψ) *
          (S.normX V).size (φ - ψ) := by
  have h : gaugeRemainder β Γ φ - gaugeRemainder β Γ ψ = gaugeFlux β φ Γ - gaugeFlux β ψ Γ :=
    sub_sub_sub_cancel_right _ _ _
  rw [h]
  exact seriesFlux_lipschitz (P := Elliptic.X ℝ V) (Q := H1 ℝ (Form V)) (A := action β)
    (D := (dX V).toContinuousLinearMap) (NP := S.normX V) (NQ := S.normH V)
    (S.actionRate_nonneg hc) (S.action_size hc hβ) S.normX_dX Γ hφ hψ

end RegularLeaf
end Curvature.Coulomb
