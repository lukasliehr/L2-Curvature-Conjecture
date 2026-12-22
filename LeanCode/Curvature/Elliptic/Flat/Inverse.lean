import Curvature.Elliptic.Flat.Source

/-!
# Improving the norm of a given Euclidean gradient

Lemma `st:fd172-1:flat-inverse`. A finite iteration in the target class stays at an error
of the given class. The error halves at every step, because curl-free fields with zero
divergence vanish in a sum of two spaces. Fatou along an almost everywhere convergent
subsequence gives the bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)

section Pair

variable {p r : ℝ} {Y Z : Field} {φ : X → ℝ}

/-- The pairing with the gradient of a test. -/
def pair (Z : Field) (φ : X → ℝ) : ℝ := ∫ x, ∑ a, Z x a * D a φ x

theorem pair_congr (h : Y =ᵐ[volume] Z) (φ : X → ℝ) : pair Y φ = pair Z φ :=
  integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

theorem pair_neg (Z : Field) (φ : X → ℝ) : pair (fun x => -Z x) φ = -pair Z φ := by
  rw [pair,pair,← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp

variable (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
include hφ hk

theorem gradient_integrable (hp : 1 ≤ p) (hZ : MemLp Z (ENNReal.ofReal p) volume) :
    Integrable (fun x => ∑ a, Z x a * D a φ x) volume :=
  integrable_finsetSum _ fun a _ =>
    pair_integrable hp hZ a (D_smooth a hφ).continuous (D_support a hk)

theorem pair_add (hp : 1 ≤ p) (hr : 1 ≤ r) (hY : MemLp Y (ENNReal.ofReal p) volume)
    (hZ : MemLp Z (ENNReal.ofReal r) volume) : pair (fun x => Y x + Z x) φ = pair Y φ + pair Z φ := by
  rw [pair,pair,pair,← integral_add (gradient_integrable hφ hk hp hY) (gradient_integrable hφ hk hr hZ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [PiLp.add_apply,add_mul,Finset.sum_add_distrib]

end Pair

section Curl

variable {p r : ℝ} {Y Z : Field}

theorem CurlFree.congr (hY : CurlFree Y) (h : Y =ᵐ[volume] Z) : CurlFree Z := by
  intro a c φ hφ hk
  have he (i j : Fin 3) : ∫ x, Z x i * D j φ x = ∫ x, Y x i * D j φ x :=
    integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])
  rw [he,he]
  exact hY a c φ hφ hk

theorem CurlFree.neg (hZ : CurlFree Z) : CurlFree fun x => -Z x := by
  intro a c φ hφ hk
  simp only [PiLp.neg_apply,neg_mul,integral_neg]
  rw [hZ a c φ hφ hk]

theorem CurlFree.add (hY : CurlFree Y) (hZ : CurlFree Z) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hY' : MemLp Y (ENNReal.ofReal p) volume) (hZ' : MemLp Z (ENNReal.ofReal r) volume) :
    CurlFree fun x => Y x + Z x := by
  intro a c φ hφ hk
  have h (i j : Fin 3) : ∫ x, (Y x + Z x) i * D j φ x =
      (∫ x, Y x i * D j φ x) + ∫ x, Z x i * D j φ x := by
    rw [← integral_add (pair_integrable hp hY' i (D_smooth j hφ).continuous (D_support j hk))
      (pair_integrable hr hZ' i (D_smooth j hφ).continuous (D_support j hk))]
    exact integral_congr_ae (.of_forall fun x => add_mul _ _ _)
  rw [h,h,hY a c φ hφ hk,hZ a c φ hφ hk]

end Curl

section Action

variable {E : X → X →L[ℝ] X} (hE : AEStronglyMeasurable E volume) {e : ℝ}
    (he : ∀ᵐ x ∂(volume : Measure X), ‖E x‖ ≤ e)
include hE he

theorem act_mem {p : ℝ≥0∞} {V : Field} (hV : MemLp V p volume) :
    MemLp (fun x => E x (V x)) p volume := by
  refine hV.of_le_mul (c := e)
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hE.prodMk hV.1)) ?_
  filter_upwards [he] with x hx
  exact ((E x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication by a bounded coefficient on a Lebesgue class. -/
def act {p : ℝ≥0∞} (V : Lp X p (volume : Measure X)) : Lp X p (volume : Measure X) :=
  (act_mem hE he (Lp.memLp V)).toLp _

theorem act_ae {p : ℝ≥0∞} (V : Lp X p (volume : Measure X)) :
    ⇑(act hE he V) =ᵐ[volume] fun x => E x (V x) := (act_mem hE he (Lp.memLp V)).coeFn_toLp

theorem act_norm {p : ℝ≥0∞} (V : Lp X p (volume : Measure X)) : ‖act hE he V‖ ≤ e * ‖V‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [act_ae hE he V,he] with x hx hx'
  rw [hx]
  exact ((E x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx' (norm_nonneg _))

end Action

section Iteration

variable {p r : ℝ} (hp : 3/2 < p) (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (source p))]
    {E : X → X →L[ℝ] X} (hE : AEStronglyMeasurable E volume) {e : ℝ}
    (he : ∀ᵐ x ∂(volume : Measure X), ‖E x‖ ≤ e)

omit [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (source p))] in
theorem above_one (hp : 3/2 < p) : 1 < p := by linarith

/-- The iteration in the target class. -/
def iterate (V : Lp X (ENNReal.ofReal p) (volume : Measure X)) :
    ℕ → Lp X (ENNReal.ofReal p) (volume : Measure X)
  | 0 => 0
  | j + 1 => V - T (above_one hp) (act hE he (iterate V j))

/-- The errors in the given class. -/
def errors (W : Lp X (ENNReal.ofReal r) (volume : Measure X)) :
    ℕ → Lp X (ENNReal.ofReal r) (volume : Measure X)
  | 0 => W
  | j + 1 => -T hr (act hE he (errors W j))

theorem step_norm {s : ℝ} (hs : 1 < s) [Fact (1 ≤ ENNReal.ofReal s)] (h : e * ‖T hs‖ ≤ 1/2)
    (V : Lp X (ENNReal.ofReal s) (volume : Measure X)) :
    ‖T hs (act hE he V)‖ ≤ ‖V‖ / 2 := by
  calc _ ≤ ‖T hs‖ * (e * ‖V‖) :=
        ((T hs).le_opNorm _).trans (mul_le_mul_of_nonneg_left (act_norm hE he V) (norm_nonneg _))
    _ = e * ‖T hs‖ * ‖V‖ := by ring
    _ ≤ 1/2 * ‖V‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

omit [Fact (1 ≤ ENNReal.ofReal (source p))] in
theorem iterate_norm (h : e * ‖T (above_one hp)‖ ≤ 1/2)
    (V : Lp X (ENNReal.ofReal p) (volume : Measure X)) (j : ℕ) :
    ‖iterate hp hE he V j‖ ≤ 2 * ‖V‖ := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    rw [iterate]
    refine (norm_sub_le _ _).trans ?_
    have := step_norm hE he (above_one hp) h (iterate hp hE he V j)
    linarith

theorem errors_norm (h : e * ‖T hr‖ ≤ 1/2) (W : Lp X (ENNReal.ofReal r) (volume : Measure X))
    (j : ℕ) : ‖errors hr hE he W j‖ ≤ (1/2) ^ j * ‖W‖ := by
  induction j with
  | zero => simp [errors]
  | succ j ih =>
    rw [errors,norm_neg]
    refine (step_norm hE he hr h _).trans ?_
    rw [pow_succ]
    linarith

end Iteration

/-- A curl-free field of `L^r` with a source in the class of `p` belongs to `L^p`. -/
theorem flat_inverse {p r : ℝ} (hp : 3/2 < p) (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (source p))]
    {E : X → X →L[ℝ] X} (hE : AEStronglyMeasurable E volume) {e : ℝ}
    (he : ∀ᵐ x ∂(volume : Measure X), ‖E x‖ ≤ e) (h₁ : e * ‖T (above_one hp)‖ ≤ 1/2)
    (h₂ : e * ‖T hr‖ ≤ 1/2) (h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X))
    (B : Lp X (ENNReal.ofReal p) (volume : Measure X)) {Z : Field}
    (hZ : MemLp Z (ENNReal.ofReal r) volume) (hc : CurlFree Z)
    (hd : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pair (fun x => Z x + E x (Z x)) φ = -(∫ x, h x * φ x) + pair B φ) :
    MemLp Z (ENNReal.ofReal p) volume ∧ eLpNorm Z (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (‖S hp h‖ + ‖T (above_one hp) B‖)) := by
  have hp₁ := above_one hp
  set V := S hp h + T hp₁ B with hV
  set U := iterate hp hE he V
  set W := errors hr hE he (hZ.toLp Z)
  have hVc : CurlFree V := ((S_curl hp h).add (T_curl hp₁ B) hp₁.le hp₁.le (Lp.memLp _)
    (Lp.memLp _)).congr (Lp.coeFn_add _ _).symm
  have hVd (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      pair V φ = -(∫ x, h x * φ x) + pair B φ := by
    rw [pair_congr (Lp.coeFn_add _ _) φ]
    exact (pair_add hφ hk hp₁.le hp₁.le (Lp.memLp _) (Lp.memLp _)).trans
      (congrArg₂ (· + ·) (S_divergence hp h φ hφ hk) (T_divergence hp₁ B φ hφ hk))
  have key (j : ℕ) : ⇑(W j) =ᵐ[volume] fun x => Z x - U j x := by
    induction j with
    | zero =>
      filter_upwards [hZ.coeFn_toLp,Lp.coeFn_zero X (ENNReal.ofReal p) (volume : Measure X)] with x hx hx'
      change (hZ.toLp Z) x = Z x - (0 : Lp X (ENNReal.ofReal p) (volume : Measure X)) x
      rw [hx,hx']
      simp
    | succ j ih =>
      set A := act hE he (W j)
      set A' := act hE he (U j)
      have hU : ⇑(U (j+1)) =ᵐ[volume] fun x => V x + -T hp₁ A' x := by
        refine (Lp.coeFn_sub V (T hp₁ A')).trans (.of_eq ?_)
        funext x
        exact sub_eq_add_neg _ _
      have hUc : CurlFree (U (j+1)) := (hVc.add (T_curl hp₁ A').neg hp₁.le hp₁.le (Lp.memLp _)
        (Lp.memLp _).neg).congr hU.symm
      have hY₁ : MemLp (fun x => Z x + T hr A x) (ENNReal.ofReal r) volume := hZ.add (Lp.memLp _)
      have hY₂ : MemLp (fun x => -U (j+1) x) (ENNReal.ofReal p) volume := (Lp.memLp _).neg
      have hz := curl_uniqueness hr hp₁ hY₁ hY₂ ?_ ((hc.add (T_curl hr A) hr.le hr.le hZ
        (Lp.memLp _)).add hUc.neg hr.le hp₁.le hY₁ hY₂)
      · filter_upwards [hz,Lp.coeFn_neg (T hr A)] with x hx hx'
        change (-T hr A : Lp X (ENNReal.ofReal r) (volume : Measure X)) x = _
        rw [hx']
        change Z x + T hr A x + -U (j+1) x = 0 at hx
        rw [Pi.neg_apply,neg_eq_iff_add_eq_zero]
        rw [← hx]
        abel
      · intro φ hφ hk
        change pair _ φ = _
        have hEZ := act_mem hE he hZ
        have hs : pair A φ + pair A' φ = pair (fun x => E x (Z x)) φ := by
          rw [← pair_add hφ hk hr.le hp₁.le (Lp.memLp A) (Lp.memLp A')]
          refine pair_congr ?_ φ
          filter_upwards [act_ae hE he (W j),act_ae hE he (U j),ih] with x hx hx' hx''
          rw [hx,hx',hx'',map_sub,sub_add_cancel]
        have hd' := hd φ hφ hk
        rw [pair_add hφ hk hr.le hr.le hZ hEZ] at hd'
        have hn : MemLp (fun x => -T hp₁ A' x) (ENNReal.ofReal p) volume := (Lp.memLp _).neg
        rw [pair_add hφ hk hr.le hp₁.le hY₁ hY₂,pair_add hφ hk hr.le hr.le hZ (Lp.memLp _),pair_neg,
          pair_congr hU φ,pair_add hφ hk hp₁.le hp₁.le (Lp.memLp V) hn,pair_neg,hVd φ hφ hk]
        have ht₁ : pair (T hr A) φ = pair A φ := T_divergence hr A φ hφ hk
        have ht₂ : pair (T hp₁ A') φ = pair A' φ := T_divergence hp₁ A' φ hφ hk
        rw [ht₁,ht₂]
        simp only [Pi.zero_apply,zero_mul,integral_zero,neg_zero]
        linarith
  have hlim : Tendsto W atTop (𝓝 0) := by
    refine squeeze_zero_norm (errors_norm hr hE he h₂ (hZ.toLp Z)) ?_
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_const
      ‖hZ.toLp Z‖
    rwa [zero_mul] at ht
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have ha : ∀ᵐ x ∂(volume : Measure X), Tendsto (fun j => U (k j) x) atTop (𝓝 (Z x)) := by
    filter_upwards [hk',ae_all_iff.mpr key,Lp.coeFn_zero X (ENNReal.ofReal r) (volume : Measure X)]
      with x hx hx' hx''
    rw [hx''] at hx
    have ht := (tendsto_const_nhds (x := Z x)).sub hx
    rw [Pi.zero_apply,sub_zero] at ht
    refine ht.congr fun j => ?_
    rw [hx',sub_sub_cancel]
  have hb (j : ℕ) : eLpNorm (U (k j)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (‖S hp h‖ + ‖T hp₁ B‖)) := by
    rw [← Lp.enorm_def,← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((iterate_norm hp hE he h₁ V (k j)).trans ?_)
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
  have hf : eLpNorm Z (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (2 * (‖S hp h‖ + ‖T hp₁ B‖)) :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => Lp.aestronglyMeasurable (U (k j))) Z ha).trans
      ((liminf_le_liminf (.of_forall hb)).trans (liminf_const _).le)
  exact ⟨⟨hZ.1,hf.trans_lt ENNReal.ofReal_lt_top⟩,hf⟩

section Margin

/-- The exponents of the slice estimates. -/
def exponents : Finset ℝ := {14/9,2,3,6}

theorem exponents_range {p : ℝ} (h : p ∈ exponents) : 3/2 < p := by
  simp only [exponents,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- The operator norm of the divergence source, extended by zero. -/
def cost (p : ℝ) : ℝ := if h : 1 < p then letI := fact_one h; ‖T h‖ else 0

theorem cost_eq {p : ℝ} (h : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] : cost p = ‖T h‖ := dif_pos h

/-- The margin `γ₀` of the slice estimates. -/
def margin : ℝ := (2 * (1 + exponents.sup' ⟨2,by simp [exponents]⟩ cost))⁻¹

theorem cost_nonneg (p : ℝ) : 0 ≤ cost p := by
  unfold cost
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem margin_pos : 0 < margin := by
  have h : cost 2 ≤ exponents.sup' ⟨2,by simp [exponents]⟩ cost :=
    Finset.le_sup' cost (by simp [exponents])
  have := (cost_nonneg 2).trans h
  exact inv_pos.mpr (by linarith)

theorem margin_mul {p : ℝ} (h : p ∈ exponents) : margin * cost p ≤ 1/2 := by
  have h' : cost p ≤ exponents.sup' ⟨2,by simp [exponents]⟩ cost := Finset.le_sup' cost h
  have h₀ := (cost_nonneg p).trans h'
  rw [margin,inv_mul_le_iff₀ (by linarith)]
  linarith

/-- One margin covers every pair of exponents. -/
theorem flat_inverse_margin {p r : ℝ} (hp : p ∈ exponents) (hr : r ∈ exponents)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (source p))]
    {E : X → X →L[ℝ] X} (hE : AEStronglyMeasurable E volume)
    (he : ∀ᵐ x ∂(volume : Measure X), ‖E x‖ ≤ margin)
    (h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X))
    (B : Lp X (ENNReal.ofReal p) (volume : Measure X)) {Z : Field}
    (hZ : MemLp Z (ENNReal.ofReal r) volume) (hc : CurlFree Z)
    (hd : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pair (fun x => Z x + E x (Z x)) φ = -(∫ x, h x * φ x) + pair B φ) :
    MemLp Z (ENNReal.ofReal p) volume ∧ eLpNorm Z (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (‖S (exponents_range hp) h‖ + ‖T (above_one (exponents_range hp)) B‖)) :=
  flat_inverse (exponents_range hp) (above_one (exponents_range hr)) hE he
    ((congrArg _ (cost_eq _)).symm.trans_le (margin_mul hp))
    ((congrArg _ (cost_eq _)).symm.trans_le (margin_mul hr)) h B hZ hc hd

end Margin

end Curvature.Elliptic.Flat
