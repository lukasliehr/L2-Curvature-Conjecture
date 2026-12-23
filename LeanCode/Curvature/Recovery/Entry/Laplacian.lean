import Curvature.Recovery.Entry.Commutator
import Curvature.Recovery.Entry.Principal

/-!
# The lapse square in the Laplacian commutator

Lemma `st:fd171-2:laplacian`. The equation `-Δ(n²F) = n²(□f + R_u)` with `F = □u` and `f = -Δu` is
exact on the closed slab. The two principal contractions, the frame derivatives of `H a_i` and the
products of the table bound `R_u` in `L²_t Ḣ⁻¹`. No norm of `F` enters.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family BoxIndex boxFamily)
open Connection.Family
open GlobalChart (sobolevFactor)
open ReferenceLapse (one_le_sobolev)

variable {Λ L S m U b F : ℝ} {u : ChartPoint → ℝ}

private theorem top_ne : (⊤:ℝ≥0∞) ≠ 0 := ENNReal.top_ne_zero
private theorem six_two : (6:ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ :=
  reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem two_six : (2:ℝ≥0∞)⁻¹ + 6⁻¹ = (3/2)⁻¹ := (add_comm _ _).trans six_two
private theorem four_four : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ :=
  reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem three_two : (3:ℝ≥0∞)⁻¹ + 2⁻¹ = (6/5)⁻¹ :=
  reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem half_six : (3/2:ℝ≥0∞)⁻¹ + 6⁻¹ = (6/5)⁻¹ :=
  reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)

namespace LowForcingData

variable (D : LowForcingData Λ L S m)

/-- The rate of the acceleration in `L²`. -/
theorem acceleration_rate (hF : L ≤ F) : FamilyBound D.toFields accel.T ⊤ 2 (F*m) := fun i =>
  (MixedBound.entry (fun i => (D.dT_smooth (D.a_smooth i)).continuousOn) D.scale_nonneg
    D.lapse_bounds.rate_two i).weaken (mul_le_mul_of_nonneg_right hF D.size.le)

/-- The coefficients in front of `du` and `Tu`, with exponents `(6,2)` and `(4,4,6)`. -/
theorem boxFamily_bound (H : D.toFramed.CurlFactors (F*m)) (hF : 1 ≤ F) (hL : L ≤ F) :
    FamilyBound D.toFields boxFamily ⊤ (3/2) (F^3*m^2) := by
  have hB := D.metricFamily
  have hm := D.size.le
  have h₂ : F*m*(F*m) ≤ F^3*m^2 := by
    have h : F^2*m^2 ≤ F^3*m^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hF (by norm_num)) (sq_nonneg m)
    linarith
  have h₃ : F*m*(F*m)*(F*m) ≤ F^3*m^2 := by
    have h : F^3*m^2*m ≤ F^3*m^2*1 := mul_le_mul_of_nonneg_left D.small (by positivity)
    linarith
  have h₄ : FamilyBound D.toFields conn ⊤ 4 (F*m) :=
    (H.space 4 ⟨by norm_num,by norm_num⟩).union (H.time 4 ⟨le_rfl,by norm_num⟩)
  refine .union (.weaken (H.conn_six.prod hB (((H.space_d.union_d H.time_d).union H.space_T).union
    (D.acceleration_rate hL)) six_two recip_top top_ne top_ne) h₂) ?_
  exact ((h₄.prod hB h₄ four_four recip_top top_ne top_ne).prod hB H.conn_six two_six recip_top
    top_ne top_ne).weaken h₃

end LowForcingData

namespace ScalarEntry

variable {D : LowForcingData Λ L S m} (H : ScalarEntry D U b u)
include H

theorem scale_nonneg : 0 ≤ U*m := mul_nonneg (zero_le_one.trans H.one_le_U) D.size.le

theorem gradient_entry (i : Fin 3) : MixedBound D.toFields ⊤ 6 (D.ds u i) (U*m) :=
  .entry (fun i => (D.ds_smooth H.smooth i).continuousOn) H.scale_nonneg H.bounds.gradient_six i

theorem time_entry : MixedBound D.toFields ⊤ 6 (D.dT u) (U*m) :=
  ⟨(D.dT_smooth H.smooth).continuousOn,H.scale_nonneg,H.bounds.time_six⟩

theorem mixed_entry (i : Fin 3) : MixedBound D.toFields ⊤ 2 (D.ds (D.dT u) i) (U*m) :=
  .entry (fun i => (D.ds_smooth (D.dT_smooth H.smooth) i).continuousOn) H.scale_nonneg
    H.bounds.gradient_time i

theorem hessian_entry (i j : Fin 3) : MixedBound D.toFields ⊤ 2 (D.hessArray u (i,j)) (U*m) :=
  .entry (fun p => (D.hessArray_smooth H.smooth p).continuousOn) H.scale_nonneg H.bounds.hessian
    (i,j)

theorem spatial_entry : MixedBound D.toFields ⊤ 2 (D.spatialWave u) (U*m) :=
  ⟨(D.spatialWave_smooth H.smooth).continuousOn,H.scale_nonneg,H.bounds.spatial⟩

/-- The products `𝒜² d_i d_j u`, with `d_i d_j u = (∇²u)_ij + r_i^p_j d_p u`. -/
theorem second_word (HF : D.toFramed.CurlFactors (F*m)) (h : (conn * conn).Index) (i j : Fin 3) :
    MixedBound D.toFields ⊤ (6/5) (fun z => D.value (conn * conn) h z * D.ds (D.ds u j) i z)
      (F*m*(F*m)*(U*m) + ∑ _p : Fin 3, F*m*(F*m)*(F*m)*(U*m)) := by
  have hB := D.metricFamily
  have h₄ : FamilyBound D.toFields conn ⊤ 4 (F*m) :=
    (HF.space 4 ⟨by norm_num,by norm_num⟩).union (HF.time 4 ⟨le_rfl,by norm_num⟩)
  have h₁ := (HF.conn_square h).mul hB (H.hessian_entry i j) three_two recip_top top_ne top_ne
  have h₂ := MixedBound.sum hB (fun p : Fin 3 =>
    (((h₄.prod hB h₄ four_four recip_top top_ne top_ne) h).mul hB
      (HF.space 6 ⟨by norm_num,le_rfl⟩ (i,p.succ,j.succ)) two_six recip_top top_ne top_ne).mul hB
        (H.gradient_entry p) half_six recip_top top_ne top_ne) one_le_six_fifths le_top
  refine (h₁.add hB h₂ one_le_six_fifths le_top).congr fun z hz => ?_
  have he := D.hess_entry H.smooth hz i j
  change D.hessArray u (i,j) z = _ at he
  rw [he,mul_sub,Finset.mul_sum]
  have hs : ∑ p : Fin 3, D.value (conn * conn) h z * D.value space (i,p.succ,j.succ) z *
      D.ds u p z = ∑ p : Fin 3, D.value (conn * conn) h z *
        (D.A i.succ z p.succ j.succ * D.ds u p z) := Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
  rw [hs]
  ring

/-- Every product of the remainder is of size `m²` in `L^∞_t L^(6/5)`. -/
theorem boxTerm_bound (HF : D.toFramed.CurlFactors (F*m)) (hF : 1 ≤ F) (hL : L ≤ F) (h : BoxIndex) :
    MixedBound D.toFields ⊤ (6/5) (D.boxTerm u h) (4*(F^3*U)*m^2) := by
  have hB := D.metricFamily
  have hm := D.size.le
  have hU := zero_le_one.trans H.one_le_U
  have hF₀ := zero_le_one.trans hF
  have p₃ : m^3 ≤ m^2 := pow_le_pow_of_le_one hm D.small (by norm_num)
  have p₄ : m^4 ≤ m^2 := pow_le_pow_of_le_one hm D.small (by norm_num)
  have f₂ : F^2*U ≤ F^3*U := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hF (by norm_num)) hU
  have hc : 0 ≤ F^3*U := by positivity
  have h₂ : F*m*(F*m)*(U*m) ≤ F^3*U*m^2 :=
    (by ring : F*m*(F*m)*(U*m) = F^2*U*m^3).trans_le (mul_le_mul f₂ p₃ (by positivity) hc)
  have h₃ : F*m*(F*m)*(F*m)*(U*m) ≤ F^3*U*m^2 :=
    (by ring : F*m*(F*m)*(F*m)*(U*m) = F^3*U*m^4).trans_le (mul_le_mul_of_nonneg_left p₄ hc)
  have h₁ : F^3*m^2*(U*m) ≤ F^3*U*m^2 :=
    (by ring : F^3*m^2*(U*m) = F^3*U*m^3).trans_le (mul_le_mul_of_nonneg_left p₃ hc)
  have hp : 0 ≤ F^3*U*m^2 := by positivity
  have hK := D.boxFamily_bound HF hF hL
  rcases h with ⟨h,⟨i,j⟩ | i⟩ | ⟨h,i | _⟩
  · refine (H.second_word HF h i j).weaken ?_
    rw [Fin.sum_univ_three]
    linarith
  · exact ((HF.conn_square h).mul hB (H.mixed_entry i) three_two recip_top top_ne top_ne).weaken
      (by linarith)
  · exact ((hK h).mul hB (H.gradient_entry i) half_six recip_top top_ne top_ne).weaken (by linarith)
  · exact ((hK h).mul hB H.time_entry half_six recip_top top_ne top_ne).weaken (by linarith)

end ScalarEntry

theorem Framed.boxTerm_smooth {s : ℝ} (B : Framed s) (hu : ContDiffOn ℝ ∞ u (slab s))
    (h : BoxIndex) : ContDiffOn ℝ ∞ (B.boxTerm u h) (slab s) := by
  rcases h with ⟨h,⟨i,j⟩ | i⟩ | ⟨h,i | _⟩
  · exact (B.value_smooth _ h).mul (B.ds_smooth (B.ds_smooth hu j) i)
  · exact (B.value_smooth _ h).mul (B.ds_smooth (B.dT_smooth hu) i)
  · exact (B.value_smooth _ h).mul (B.ds_smooth hu i)
  · exact (B.value_smooth _ h).mul (B.dT_smooth hu)

/-- A fixed combination of products, over an arbitrary finite index type. -/
theorem LowForcingData.dual_combination (D : LowForcingData Λ L S m) {α : Type*} [Fintype α]
    (c : α → ℝ) {x : α → ChartPoint → ℝ} {e : ℝ} (hx : ∀ a, ContDiffOn ℝ ∞ (x a) (slab S))
    (hb : ∀ a, MixedBound D.toFields ⊤ (6/5) (x a) e) :
    DualBound D.toFields (fun z => ∑ a, c a * x a z)
      (sobolevFactor Λ ^ 2 * ((∑ a, |c a|) * e)) := by
  refine D.dual_source (.sum fun a _ => contDiffOn_const.mul (hx a)) (.two_top D.time ?_)
  rw [Finset.sum_mul]
  exact .sum D.metricFamily (fun a => (hb a).scale D.metricFamily top_ne (c a))
    one_le_six_fifths le_top

section Budget

variable {W σ K K' : ℝ} (hW : 0 ≤ W) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hF : 0 ≤ F)
    (hU : 0 ≤ U)
include hW hσ hK hK' hF hU

private theorem rest_nonneg :
    0 ≤ 12*W*(F*U) + σ*K'*(F^2*U) + 6*σ*(F*U) + σ*K*(4*(F^3*U)) := by positivity

private theorem rest_size (C₀ : ℝ) (hb : 0 ≤ b) (h₂ : m^2 ≤ b) (h₃ : m^3 ≤ b) :
    4*(C₀*b) + 2*(C₀*b) + 4*(3*(W*(F*m*(U*m)))) + σ*(K'*(F*m*(F*m))*(U*m)) +
      2*(σ*(3*(F*m*(U*m)))) + σ*(K*(4*(F^3*U)*m^2)) ≤
        (1 + (6*C₀ + (12*W*(F*U) + σ*K'*(F^2*U) + 6*σ*(F*U) + σ*K*(4*(F^3*U)))))*b := by
  have t₁ : 12*W*(F*U)*m^2 ≤ 12*W*(F*U)*b := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have t₂ : σ*K'*(F^2*U)*m^3 ≤ σ*K'*(F^2*U)*b := mul_le_mul_of_nonneg_left h₃ (by positivity)
  have t₃ : 6*σ*(F*U)*m^2 ≤ 6*σ*(F*U)*b := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have t₄ : σ*K*(4*(F^3*U))*m^2 ≤ σ*K*(4*(F^3*U))*b :=
    mul_le_mul_of_nonneg_left h₂ (by positivity)
  linarith

end Budget

/-- **Lemma** `st:fd171-2:laplacian`. With `F = □u` and `f = -Δu` the equation for `n²F` holds at
every point of the closed slab, and the rest is bounded in `L²_t Ḣ⁻¹`. The constant is chosen after
`Λ`, `L` and `U`. -/
theorem laplacian_commutator (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hU : 1 ≤ U) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m b : ℝ} (D : LowForcingData Λ L S m) {u : ChartPoint → ℝ}, ScalarEntry D U b u →
      (∀ z ∈ slab S, -D.lap (fun y => D.n y ^ 2 * D.box u y) z =
        D.n z ^ 2 * (D.box (fun y => -D.lap u y) z + D.laplacianRest u z)) ∧
      D.mixedDual (D.laplacianRest u) ≤ ENNReal.ofReal (C*b) := by
  have h₁ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  obtain ⟨C₀,hC₀,h₀⟩ := principal_contractions hΛ hL hU
  obtain ⟨c,r,hc⟩ := Framed.laplacianRest_list
  set F : ℝ := 2*L + sobolevFactor Λ with hFd
  have hF : 1 ≤ F := by linarith
  have hLF : L ≤ F := by linarith
  obtain ⟨K,hKc⟩ : ∃ K : ℝ, ∑ h, |c h| = K := ⟨_,rfl⟩
  obtain ⟨K',hKr⟩ : ∃ K' : ℝ, ∑ h, |r h| = K' := ⟨_,rfl⟩
  have hK : 0 ≤ K := (Finset.sum_nonneg fun h _ => abs_nonneg (c h)).trans_eq hKc
  have hK' : 0 ≤ K' := (Finset.sum_nonneg fun h _ => abs_nonneg (r h)).trans_eq hKr
  set W : ℝ := 1 + √3 * sobolevFactor Λ ^ 3
  have hW : 0 ≤ W := by positivity
  set σ : ℝ := sobolevFactor Λ ^ 2
  have hσ : 0 ≤ σ := sq_nonneg _
  have hF₀ := zero_le_one.trans hF
  have hU₀ := zero_le_one.trans hU
  have hC := zero_le_one.trans hC₀
  refine ⟨1 + (6*C₀ + (12*W*(F*U) + σ*K'*(F^2*U) + 6*σ*(F*U) + σ*K*(4*(F^3*U)))),
    le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) hC)
      (rest_nonneg hW hσ hK hK' hF₀ hU₀)),
    fun {S m b} D {u} H => ⟨fun z hz => D.lapse_square_equation D.maximal D.vacuum H.smooth hz,?_⟩⟩
  have hm : 0 < m := D.size
  have hb := H.size_nonneg
  have hB := D.metricFamily
  have HF : D.toFramed.CurlFactors (F*m) := D.curl_factors
  have hs := H.smooth
  have hT := D.dT_smooth hs
  have hH := D.spatialWave_smooth hs
  have hCb : 0 ≤ C₀*b := mul_nonneg hC hb
  have e₁ : DualBound D.toFields
      (fun z => ∑ i, ∑ j, D.kk i j z * D.ds (D.ds (D.dT u) j) i z) (C₀*b) :=
    ⟨continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((D.kk_smooth i j).mul (D.ds_smooth (D.ds_smooth hT j) i)).continuousOn,hCb,
      le_self_add.trans (h₀ D H)⟩
  have e₂ : DualBound D.toFields (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      D.R (i.succ,0,j.succ,0) z * D.ds (D.ds u j) i z) (C₀*b) :=
    ⟨continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((D.R_smooth _).mul (D.ds_smooth (D.ds_smooth hs j) i)).continuousOn,hCb,
      le_add_self.trans (h₀ D H)⟩
  have e₃ := DualBound.sum hB fun i : Fin 3 => D.dual_frame ((D.a_smooth i).mul hH)
    ((((HF.accel ⊤ le_top) i).mul hB H.spatial_entry (by simp : (⊤:ℝ≥0∞)⁻¹ + 2⁻¹ = 2⁻¹) recip_top
      top_ne top_ne).two_top D.time) i
  have e₄ := D.dual_source ((ContDiffOn.sum fun h (_ : h ∈ Finset.univ) =>
      contDiffOn_const.mul (D.value_smooth (conn * conn) h)).mul hH)
    (((HF.conn_square.combination hB (by norm_num) le_top r).mul hB H.spatial_entry three_two
      recip_top top_ne top_ne).two_top D.time)
  have e₅ := D.dual_source (.sum fun i (_ : i ∈ Finset.univ) =>
      (D.dT_smooth (D.a_smooth i)).mul (D.ds_smooth hT i))
    ((MixedBound.sum hB (fun i : Fin 3 => (HF.accel_T i).mul hB (H.mixed_entry i) three_two
      recip_top top_ne top_ne) one_le_six_fifths le_top).two_top D.time)
  have e₆ := D.dual_combination c (D.boxTerm_smooth hs) (H.boxTerm_bound HF hF hLF)
  have h := ((((((e₁.scale hB (-4)).add hB (e₂.scale hB (-2))).add hB (e₃.scale hB (-4))).add hB
    e₄).add hB (e₅.scale hB (-2))).add hB e₆).congr
      (hc D.toFramed D.maximal D.vacuum D.coulomb hs)
  rw [hKc,hKr] at h
  refine (h.weaken ?_).le
  have hW₃ : ∑ _i : Fin 3, W * (F*m*(U*m)) = 3 * (W * (F*m*(U*m))) := by simp
  have hF₃ : ∑ _i : Fin 3, F*m*(U*m) = 3 * (F*m*(U*m)) := by simp
  have a₄ : |(-4:ℝ)| = 4 := by norm_num
  have a₂ : |(-2:ℝ)| = 2 := by norm_num
  change |(-4:ℝ)| * (C₀*b) + |(-2:ℝ)| * (C₀*b) + |(-4:ℝ)| * ∑ _i : Fin 3, W * (F*m*(U*m)) +
    σ * (K' * (F*m*(F*m)) * (U*m)) + |(-2:ℝ)| * (σ * ∑ _i : Fin 3, F*m*(U*m)) +
      σ * (K * (4*(F^3*U)*m^2)) ≤ _
  rw [hW₃,hF₃,a₄,a₂]
  exact rest_size hW hσ hK hK' hF₀ hU₀ C₀ hb H.size_le
    ((pow_le_pow_of_le_one hm.le D.small (by norm_num)).trans H.size_le)

end Curvature.Optical.Lapse
