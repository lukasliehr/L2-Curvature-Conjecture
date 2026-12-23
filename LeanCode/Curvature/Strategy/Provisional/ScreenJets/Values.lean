import Curvature.Strategy.Provisional.ScreenJets.Entries

/-!
# The Cartesian entries of the second order fields

For Lemma `st:fd152-3:screen-jets`. With the bounds of the model fields at a point the identities
for `d_Pτ`, `μ`, `Bb`, `∇_L^Pχ`, `∇_L^Pζ`, `∇_Pχ`, `∇_Pζ` and the five curvature components bound
each value on slice vectors of length at most one by `6N⁵(1+A)a`.
-/

open Finset Module Set
open scoped ContDiff Manifold
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets.PointBound

open Angular (Space Sphere)
open Chart (Form)
open Dispersive.Rays (TransportedDatum dTau mu Bb nablaL nablaP nablaP_apply betaBar)
open Optical.AngularGeometry
open Optical.BoundaryOptics (spatial)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (vsize ScreenFrame exists_frame tau metric_slice)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ} {x : Space}
    {Λ N a A : ℝ} (h : PointBound T σ θ t x Λ N a) (ht : t ∈ Icc 0 S)

/-- Terms of first and second degree are absorbed by one constant. -/
theorem absorb (hN : 1 ≤ N) (ha₀ : 0 ≤ a) (ha : a ≤ A) {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5)
    {c d s : ℝ} (hc : c ∈ Icc (0:ℝ) 6) (hd : d ∈ Icc (0:ℝ) 6)
    (hs : s ≤ c * (N^i*a) + d * (N^j*a^2)) :
    s ≤ 6*N^5*(1+A)*a := by
  have h₀ : 0 ≤ N^5 := by positivity
  have h₁ : N^i*a ≤ N^5*a := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN hi) ha₀
  have h₂ : N^j*a^2 ≤ N^5*(A*a) := mul_le_mul (pow_le_pow_right₀ hN hj)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right ha ha₀) (sq_nonneg a) h₀
  have h₃ : 0 ≤ N^5*a := mul_nonneg h₀ ha₀
  have h₄ : 0 ≤ N^5*(A*a) := mul_nonneg h₀ (mul_nonneg (ha₀.trans ha) ha₀)
  calc
    s ≤ c * (N^5*a) + d * (N^5*(A*a)) :=
      hs.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hc.1) (mul_le_mul_of_nonneg_left h₂ hd.1))
    _ ≤ 6 * (N^5*a) + 6 * (N^5*(A*a)) :=
      add_le_add (mul_le_mul_of_nonneg_right hc.2 h₃) (mul_le_mul_of_nonneg_right hd.2 h₄)
    _ = _ := by ring

include h

theorem c_nonneg : 0 ≤ N*a := mul_nonneg (zero_le_one.trans h.one_le) h.nonneg

include ht

/-- An orthonormal frame of the screen has Euclidean lengths at most `√Λ`. -/
theorem exists_frame_le : ∃ e : Fin 2 → Event, ScreenFrame (T.phase σ) (t,x) θ e ∧
    ∀ B, ‖(e B).2‖^2 ≤ N := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨e,he⟩ := exists_frame (T.phase σ) (p := (t,x)) ht hθ
  refine ⟨e,he,fun B => ?_⟩
  have h₀ : (e B).1 = 0 :=
    ((Optical.PhaseSlab.mem_screen (T.phase σ) (p := (t,x)) ht hθ).mp (he.mem B)).1
  have h₁ : T.slab.h t x (e B).2 (e B).2 = 1 := by
    have h₂ := he.ortho B B
    rw [if_pos rfl,metric_slice T.slab,h₀,mul_zero,zero_add] at h₂
    exact h₂
  have h₂ := h.lower (e B).2
  rw [h₁,inv_mul_le_iff₀ h.pos,mul_one] at h₂
  exact h₂.trans h.le

theorem chi_value (X Y : Event) :
    |((T.phase σ).jet (t,x) θ).chi X Y| ≤ N*a*‖X.2‖*‖Y.2‖ := by
  rw [jet_chi T σ θ ht x]
  exact ((chi (state T σ θ t x)).le_opNorm₂ X.2 Y.2).trans (by
    gcongr
    exact h.first_le.2.1)

theorem zeta_value (X : Event) : |((T.phase σ).jet (t,x) θ).zeta X| ≤ N*a*‖X.2‖ := by
  rw [jet_zeta T σ θ ht x]
  exact ((zeta (state T σ θ t x)).le_opNorm X.2).trans (by
    gcongr
    exact h.first_le.2.2.1)

theorem kappaBar_value (X : Event) : |((T.phase σ).jet (t,x) θ).U X| ≤ N*a*‖X.2‖ := by
  rw [jet_U T σ θ ht x]
  exact ((kappaBar (state T σ θ t x)).le_opNorm X.2).trans (by
    gcongr
    exact h.first_le.2.2.2.1)

/-- The square of the screen length of `χ`. -/
theorem normSq_value : |(input T σ θ).normSq (t,x)| ≤ 4*(N^4*a^2) := by
  have hz := mem_slab ht x
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have H := input_jet T σ θ
  obtain ⟨e,he,hv⟩ := h.exists_frame_le ht
  have hp (v : Space) : (input T σ θ).proj (t,x) v =
      ∑ B, spatial (input T σ θ).a (t,x) (e B).2 v • (e B).2 := by
    have h₁ := congrArg Prod.snd
      ((H.proj hz ((0:ℝ),v)).symm.trans (he.proj (p := (t,x)) ht hθ ((0:ℝ),v)))
    rw [Prod.snd_sum] at h₁
    refine h₁.trans (sum_congr rfl fun B _ => ?_)
    have hm : T.slab.metric (t,x) ((0:ℝ),v) (e B) = spatial (input T σ θ).a (t,x) (e B).2 v := by
      rw [metric_slice,mul_zero,zero_mul,zero_add,← H.metric hz]
      exact (input T σ θ).spatial_symm hz _ _
    exact congrArg (· • (e B).2) hm
  rw [((input T σ θ).contractions hz (input_regular T σ θ ht x) (fun B => (e B).2) hp).2,
    input_chi T σ θ ht x]
  have hb (B C) : chi (state T σ θ t x) (e B).2 (e C).2 ^ 2 ≤ N^4*a^2 := by
    have h₁ : |chi (state T σ θ t x) (e B).2 (e C).2| ≤ N*a*‖(e B).2‖*‖(e C).2‖ :=
      ((chi (state T σ θ t x)).le_opNorm₂ _ _).trans (by
        gcongr
        exact h.first_le.2.1)
    calc
      _ ≤ (N*a*‖(e B).2‖*‖(e C).2‖)^2 := (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
      _ = (N*a)^2*(‖(e B).2‖^2*‖(e C).2‖^2) := by ring
      _ ≤ (N*a)^2*(N*N) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hv B) (hv C) (sq_nonneg _) (zero_le_one.trans h.one_le)) (sq_nonneg _)
      _ = _ := by ring
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  linarith [hb 0 0,hb 0 1,hb 1 0,hb 1 1]

/-- The product `χ²` on vectors of length at most one. -/
theorem mul_value {X Y : Event} (hX : ‖X.2‖ ≤ 1) (hY : ‖Y.2‖ ≤ 1) :
    |T.slab.mul (t,x) ((T.phase σ).jet (t,x) θ).chi ((T.phase σ).jet (t,x) θ).chi X Y| ≤
      2*(N^3*a^2) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨e,he,hv⟩ := h.exists_frame_le ht
  have hc := h.c_nonneg
  rw [PositivePhase.mul_frame (P := T.phase σ) (p := (t,x)) ht hθ (he.proj (p := (t,x)) ht hθ)
    ((T.phase σ).laws (p := (t,x)) ht hθ).chi_proj_right X Y]
  have hb (B) : |((T.phase σ).jet (t,x) θ).chi X (e B) * ((T.phase σ).jet (t,x) θ).chi (e B) Y| ≤
      N^3*a^2 := by
    rw [abs_mul]
    calc
      _ ≤ (N*a*‖X.2‖*‖(e B).2‖)*(N*a*‖(e B).2‖*‖Y.2‖) :=
        mul_le_mul (h.chi_value ht _ _) (h.chi_value ht _ _) (abs_nonneg _) (by positivity)
      _ = (N*a)^2*(‖X.2‖*‖Y.2‖)*‖(e B).2‖^2 := by ring
      _ ≤ (N*a)^2*1*N := by
        gcongr
        · exact mul_le_one₀ hX (norm_nonneg _) hY
        · exact hv B
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_two]
  linarith [hb 0,hb 1]

/-- The product `χ·(κ̄+ζ)` on vectors of length at most one. -/
theorem mulV_value {X : Event} (hX : ‖X.2‖ ≤ 1) :
    |T.slab.mulV (t,x) ((T.phase σ).jet (t,x) θ).chi
      (((T.phase σ).jet (t,x) θ).U + ((T.phase σ).jet (t,x) θ).zeta) X| ≤ 4*(N^3*a^2) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨e,he,hv⟩ := h.exists_frame_le ht
  have hc := h.c_nonneg
  have hL := (T.phase σ).laws (p := (t,x)) ht hθ
  rw [PositivePhase.mulV_frame (P := T.phase σ) (p := (t,x)) ht hθ (he.proj (p := (t,x)) ht hθ)
    (fun Y => congrArg₂ (· + ·) (hL.U_proj Y) (hL.zeta_proj Y)) X]
  have hb (B) : |((T.phase σ).jet (t,x) θ).chi X (e B) *
      (((T.phase σ).jet (t,x) θ).U + ((T.phase σ).jet (t,x) θ).zeta) (e B)| ≤ 2*(N^3*a^2) := by
    have h₁ : |(((T.phase σ).jet (t,x) θ).U + ((T.phase σ).jet (t,x) θ).zeta) (e B)| ≤
        2*(N*a*‖(e B).2‖) := by
      rw [_root_.add_apply]
      linarith [abs_add_le (((T.phase σ).jet (t,x) θ).U (e B))
        (((T.phase σ).jet (t,x) θ).zeta (e B)),h.kappaBar_value ht (e B),h.zeta_value ht (e B)]
    rw [abs_mul]
    calc
      _ ≤ (N*a*‖X.2‖*‖(e B).2‖)*(2*(N*a*‖(e B).2‖)) :=
        mul_le_mul (h.chi_value ht _ _) h₁ (abs_nonneg _) (by positivity)
      _ = 2*((N*a)^2*‖X.2‖*‖(e B).2‖^2) := by ring
      _ ≤ 2*((N*a)^2*1*N) := by
        gcongr
        exact hv B
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_two]
  linarith [hb 0,hb 1]

/-! ### The second order fields -/

variable (ha : a ≤ A)
include ha

omit ht in
/-- The values of the fields of order one. -/
theorem first_value : |defect (state T σ θ t x)| ≤ 6*N^5*(1+A)*a ∧
    |nu (state T σ θ t x)| ≤ 6*N^5*(1+A)*a ∧ |trace (state T σ θ t x)| ≤ 6*N^5*(1+A)*a := by
  have hb {s : ℝ} (hs : s ≤ N*a) : s ≤ 6*N^5*(1+A)*a :=
    absorb h.one_le h.nonneg ha (i := 1) (j := 0) (by norm_num) (by norm_num) (c := 1) (d := 0)
      (by norm_num) (by norm_num) (by linarith [pow_one N])
  exact ⟨hb h.first_le.2.2.2.2.1,hb h.first_le.2.2.2.2.2.1,hb h.first_le.2.2.2.2.2.2⟩

theorem dTau_value {v : Space} (hv : ‖v‖ ≤ 1) :
    |dTau (T.phase σ) (t,x) θ (0,v)| ≤ 6*N^5*(1+A)*a := by
  have hc := h.c_nonneg
  rw [dTau_eq T σ θ ht x v]
  refine absorb h.one_le h.nonneg ha (i := 2) (j := 0) (by norm_num) (by norm_num) (c := 1) (d := 0)
    (by norm_num) (by norm_num) ?_
  calc
    _ ≤ (N*a)*(N*1) := by
      refine ((fderiv ℝ (fun y => trace (state T σ θ t y)) x).le_opNorm _).trans ?_
      refine mul_le_mul (h.dfirst_le ht).2.2 ?_ (norm_nonneg _) hc
      exact ((screen (coefficients T σ θ t x)).le_opNorm v).trans
        (mul_le_mul h.zeroth_le.2.2.2.2 hv (norm_nonneg _) (zero_le_one.trans h.one_le))
    _ = _ := by ring

theorem mu_value : |mu (T.phase σ) (t,x) θ| ≤ 6*N^5*(1+A)*a := by
  have hc := h.c_nonneg
  have h₁ : |fderiv ℝ (fun y => trace (state T σ θ t y)) x (unit (coefficients T σ θ t x))| ≤
      (N*a)*N := ((fderiv ℝ (fun y => trace (state T σ θ t y)) x).le_opNorm _).trans
    (mul_le_mul (h.dfirst_le ht).2.2 h.zeroth_le.2.2.2.1 (norm_nonneg _) hc)
  have h₂ := h.normSq_value ht
  obtain ⟨-,-,-,-,h₃,h₄,h₅⟩ := h.first_le
  have h₆ : |(defect (state T σ θ t x) + nu (state T σ θ t x)) * trace (state T σ θ t x)| ≤
      (N*a+N*a)*(N*a) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h₃ h₄)) h₅ (abs_nonneg _) (by positivity)
  have h₇ : N^2*a^2 ≤ N^4*a^2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one_le (by norm_num)) (sq_nonneg a)
  rw [mu_eq T σ θ ht x]
  refine absorb h.one_le h.nonneg ha (i := 2) (j := 4) (by norm_num) (by norm_num) (c := 2) (d := 6)
    (by norm_num) (by norm_num) ?_
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ?_ h₂)) h₆).trans
    (b := 2*((N*a)*N) + 4*(N^4*a^2) + (N*a+N*a)*(N*a)) ?_
  · rw [abs_mul,abs_neg,abs_two]
    exact mul_le_mul_of_nonneg_left h₁ zero_le_two
  · nlinarith

theorem Bb_value : |Bb (T.phase σ) (t,x) θ| ≤ 6*N^5*(1+A)*a := by
  have hc := h.c_nonneg
  have h₁ : |fderiv ℝ (fun y => nullLapse (coefficients T σ θ t y)) x
      (unit (coefficients T σ θ t x))| ≤ (N*a)*N :=
    ((fderiv ℝ (fun y => nullLapse (coefficients T σ θ t y)) x).le_opNorm _).trans
    (mul_le_mul (h.dzeroth_le ht).1 h.zeroth_le.2.2.2.1 (norm_nonneg _) hc)
  have h₂ : |nullLapse (coefficients T σ θ t x) * defect (state T σ θ t x)| ≤ N*(N*a) := by
    rw [abs_mul]
    exact mul_le_mul h.zeroth_le.1 h.first_le.2.2.2.2.1 (abs_nonneg _)
      (zero_le_one.trans h.one_le)
  rw [Bb_eq T σ θ ht x]
  refine absorb h.one_le h.nonneg ha (i := 2) (j := 0) (by norm_num) (by norm_num) (c := 3) (d := 0)
    (by norm_num) (by norm_num) ?_
  refine (abs_sub _ _).trans ?_
  rw [neg_mul,abs_neg,abs_mul 2,abs_two]
  nlinarith

end Curvature.Strategy.Provisional.ScreenJets.PointBound
