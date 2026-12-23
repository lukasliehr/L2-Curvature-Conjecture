import Curvature.Recovery.Order.FactorRows
import Curvature.Recovery.Order.ScalarArrays

/-!
# The first derivative of the temporal unknown

Lemma `st:fd176-1:energy`. On one leaf the unknown `v = (dTn,Tq)` solves `Δv = G + ∑ e_i G_i` with
the two finite tables of `st:fd176-1:reduced`. For `p = 2` and `p = 3` the exponents of the text put
`G` into `L^{3p/(3+p)}` and `(G_i)` into `L^p`, both with the bound `η Q₁ + η X`, where
`X = ‖dv‖₂`. The scalar estimate for frame inputs gives the same bound for `‖dv‖_p`. For small `η`
the term `η X` is absorbed at `p = 2`, and the result is substituted at `p = 3` and in the Sobolev
inequality.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology LaurentPolynomial Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Exponent
open Leafwise (size)
open Optical.FixedFace (Dominated)

/-! ### Time norms of uniform bounds -/

section Time

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ : Type*}
  [Fintype κ] (ℓ : Leaves J P M) {U : M → κ → ℝ} {B : ℝ≥0∞}

/-- Over an interval of length at most one a uniform bound of the leaf norms of an intersection is
a bound of every time norm. -/
theorem Leaves.mixedMeet_le (hJ : volume J.carrier ≤ 1) (q : ℝ≥0∞) {ps : List ℝ≥0∞}
    (h : ∀ s, ℓ.meet U ps s ≤ B) : ℓ.mixedMeet U q ps ≤ B := by
  refine (eLpNorm_le_of_ae_enorm_bound (C := B) (.of_forall h)).trans ?_
  rw [time_univ,smul_eq_mul]
  exact mul_le_of_le_one_right zero_le
    (ENNReal.rpow_le_one hJ (inv_nonneg.mpr ENNReal.toReal_nonneg))

theorem Leaves.mixed_le (hJ : volume J.carrier ≤ 1) (q p : ℝ≥0∞)
    (h : ∀ s, ℓ.slice p U s ≤ B) : ℓ.mixed q p U ≤ B :=
  (ℓ.mixed_le_sup hJ q p U).trans (iSup_le h)

end Time

/-- A finite term with a factor at most one half is absorbed. -/
theorem absorb_half {x a : ℝ≥0∞} (hx : x < ⊤) (h : x ≤ a + x / 2) : x ≤ 2 * a := by
  have h₂ : x / 2 ≤ a := by
    refine (ENNReal.add_le_add_iff_right (ENNReal.div_lt_top hx.ne two_ne_zero).ne).mp ?_
    rwa [ENNReal.add_halves]
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * a := mul_le_mul_right h₂ 2

namespace TemporalEnergy

open FamilyArray

variable {Λ : SpatialConstants} {ι : Type*} (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ 1)

/-- The first derivative `X = ‖dv‖₂` of the unknown. -/
abbrev X (i : ι) : ℝ≥0∞ := (unknown u).row 2 1 i

/-- The common bound `η Q₁ + η X`. -/
def total (i : ι) : ℝ≥0∞ :=
  ENNReal.ofReal (u i).η * (u i).Q 1 + ENNReal.ofReal (u i).η * X u i

private abbrev N (i : ι) : ℝ≥0∞ := ENNReal.ofReal (u i).η

private theorem N_le (i : ι) : N u i ≤ 1 := ENNReal.ofReal_le_one.mpr (u i).datum.small

private theorem N_mul (i : ι) (a : ℝ≥0∞) : N u i * a ≤ a :=
  mul_le_of_le_one_left zero_le (N_le u i)

private theorem budget : (fun i => N u i * (u i).Q 1) ≲ total u := .of_le fun _ => le_self_add
private theorem slopes : (fun i => N u i * X u i) ≲ total u := .of_le fun _ => le_add_self
private theorem square : (fun i => N u i * N u i) ≲ total u :=
  .le_of (fun i => mul_le_mul_right ((u i).eta_le_Q 1) _) (budget u)

section Tables

variable (hu : ∀ i, (u i).Temporal)
include hu

private theorem lapse_range (i : ι) (y : (u i).leaf) :
    lapse (u i).I (u i).g (u i).t ((u i).map y) ∈ Icc (1/2) (3/2) :=
  ⟨((hu i).lapse (u i).s y).1,((hu i).lapse (u i).s y).2.trans (by norm_num)⟩

private theorem slope_finite (i : ι) : X u i < ⊤ :=
  ((u i).jets_one 2 _).trans_lt ((hu i).two (u i).s)

private theorem six_finite (i : ι) : (unknown u).row 6 0 i < ⊤ :=
  (row_zero _ 6 i).trans_lt ((hu i).six (u i).s)

/-- The Sobolev inequality for the unknown. -/
theorem vector_six : (unknown u).row 6 0 ≲ X u :=
  sobolev_row _ (fun i => ⟨6,by norm_num,by simp,six_finite u hu i⟩) (slope_finite u hu)

omit hu in
private theorem one_le_quotient {a b : ℝ≥0∞} (h₀ : b ≠ 0) (h₁ : b ≠ ⊤) (h : b ≤ a) :
    1 ≤ a / b := by
  rwa [ENNReal.le_div_iff_mul_le (.inl h₀) (.inl h₁),one_mul]

variable {κ : Type*} [Fintype κ]

/-- The rows of the factors `H`, `U`, `Z`, `v`, `dv` and `v_b` at order one. -/
private theorem factor_rows : (part u .conn).row 4 0 ≲ N u ∧ (part u .conn).row 6 0 ≲ N u ∧
    (part u .first).row 2 0 ≲ N u ∧ (part u .vel).row 6 0 ≲ X u ∧
    (part u .dvel).row 2 0 ≲ X u ∧ (part u .boost).row 2 0 ≲ N u ∧
    (part u .boost).row 3 0 ≲ N u :=
  ⟨conn_low u (by simp),conn_low u (by simp),
    (first_two u le_rfl (Nat.zero_le 1)).trans (zero_row u),
    (vector_part u 0 6).1.symm ▸ vector_six u hu,
    (vector_part u 0 2).2.1.symm ▸ Dominated.refl (X u),
    (vector_part u 0 2).2.2.symm ▸ boost_low u hu (by simp),
    (vector_part u 0 3).2.2.symm ▸ boost_low u hu (by simp)⟩

omit hu in
private theorem cube : (fun i => N u i * N u i * N u i) ≲ total u :=
  .le_of (fun i => (mul_assoc _ _ _).trans_le (N_mul u i _)) (square u)

/-- The exponents of the text for the source `G`. -/
theorem source_row (c : κ → Entry sourceRows → ℝ[T;T⁻¹]) :
    (evaluated u c).row (6/5) 0 ≲ total u ∧ (evaluated u c).row (3/2) 0 ≲ total u := by
  have hm : (1:ℕ) ≤ 1 := le_rfl
  obtain ⟨hH₄,hH₆,hZ,hv,hdv,hb₂,hb₃⟩ := factor_rows u hu
  have hA := temporal_low u hm
  have hZ₃ := first_three u hm zero_lt_one
  have hU₂ := tag_low u hu hm (p := 2) (by simp)
  have hU₃ := tag_low u hu hm (p := 3) (by simp)
  have hU₆ := tag_low u hu hm (p := 6) (by simp)
  have quart : (fun i => N u i * N u i * N u i * N u i) ≲ total u :=
    .le_of (fun i => mul_le_of_le_one_right zero_le (N_le u i)) (cube u)
  have low : (fun i => N u i * N u i * X u i) ≲ total u :=
    .le_of (fun i => (mul_assoc _ _ _).trans_le (N_mul u i _)) (slopes u)
  have high : (fun i => N u i * N u i * (u i).Q 1) ≲ total u :=
    .le_of (fun i => (mul_assoc _ _ _).trans_le (N_mul u i _)) (budget u)
  have flip : (fun i => (u i).Q 1 * N u i) ≲ total u :=
    .le_of (fun i => (mul_comm _ _).le) (budget u)
  constructor
  · refine evaluated_row (lapse_range u hu)
      (one_le_quotient (by norm_num) (by norm_num) (by norm_num)) c fun W hW => ?_
    simp only [sourceRows,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_two hA hZ three_two (square u)
    · exact row_three hH₆ hH₆ (by rw [six_six,three_two]) hZ (cube u)
    · exact row_four hH₄ hH₄ (by rw [four_four,add_assoc,six_six,add_comm,three_two]) hH₆ hH₆ quart
    · exact row_two hU₃ hdv three_two (slopes u)
    · exact row_three hU₂ hH₆ (by rw [add_assoc,six_six,add_comm,three_two]) hv low
    · exact row_two hZ hb₃ (by rw [add_comm,three_two]) (square u)
    · exact row_three hH₄ hH₄ (by rw [four_four,add_comm,three_two]) hb₃ (cube u)
  · refine evaluated_row (lapse_range u hu)
      (one_le_quotient (by norm_num) (by norm_num) (by norm_num)) c fun W hW => ?_
    simp only [sourceRows,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_two hA hZ₃ three_three (budget u)
    · exact row_three hH₆ hH₆ (by rw [six_six,three_three]) hZ₃ high
    · exact row_four hH₆ hH₆ (by rw [six_six,add_assoc,six_six,three_three]) hH₆ hH₆ quart
    · exact row_two hU₆ hdv six_two (slopes u)
    · exact row_three hU₃ hH₆ (by rw [add_assoc,six_six,three_three]) hv low
    · exact row_two hZ₃ hb₃ three_three flip
    · exact row_three hH₆ hH₆ (by rw [six_six,three_three]) hb₃ (cube u)

/-- The exponents of the text for the fluxes `G_i`. -/
theorem flux_row (c : κ → Entry fluxRows → ℝ[T;T⁻¹]) :
    (evaluated u c).row 2 0 ≲ total u ∧ (evaluated u c).row 3 0 ≲ total u := by
  have hm : (1:ℕ) ≤ 1 := le_rfl
  obtain ⟨hH₄,hH₆,hZ,hv,hdv,hb₂,hb₃⟩ := factor_rows u hu
  have hU₃ := tag_low u hu hm (p := 3) (by simp)
  have hU₆ := tag_low u hu hm (p := 6) (by simp)
  have high : (fun i => (u i).Q 1 * N u i * N u i) ≲ total u :=
    .le_of (fun i => (mul_le_of_le_one_right zero_le (N_le u i)).trans_eq (mul_comm _ _))
      (budget u)
  constructor
  · refine evaluated_row (lapse_range u hu) (by norm_num) c fun W hW => ?_
    simp only [fluxRows,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl
    · exact row_two hH₆ (first_three u hm zero_lt_one) six_three (budget u)
    · exact row_three hH₆ hH₆ (by rw [six_six,add_comm,six_three]) hH₆ (cube u)
    · exact row_two hU₃ hv (by rw [add_comm,six_three]) (slopes u)
  · refine evaluated_row (lapse_range u hu) (by norm_num) c fun W hW => ?_
    simp only [fluxRows,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl
    · exact row_two hH₆ (first_six u hm zero_lt_one) six_six (budget u)
    · exact row_three (conn_top u hm zero_lt_one) hH₆ (by rw [ENNReal.inv_top,zero_add,six_six])
        hH₆ high
    · exact row_two hU₆ hv six_six (slopes u)

/-- The estimate for frame inputs at both exponents. -/
theorem gradient_row : (unknown u).row 2 1 ≲ total u ∧ (unknown u).row 3 1 ≲ total u := by
  obtain ⟨c,c',h⟩ := reduced_equation.{u₃,u₁,u₂}
  have hG := source_row u hu c
  have hY := flux_row u hu fun a : Fin 3 × TemporalIndex => c' a.2 a.1
  have ht (i : ι) : total u i < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((u i).Q_lt_top 1),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (slope_finite u hu i)⟩
  have hr (i : ι) (b : TemporalIndex) : ReducedForm (u i).C (fun p => temporalVector (u i).C p b)
      (c b) (c' b) := (h (u i).h).1 b
  let Y := evaluated u fun a : Fin 3 × TemporalIndex => c' a.2 a.1
  have he (i : ι) (x : (u i).leaf) (b : TemporalIndex) :
      (unknown u).lap.val i ((u i).map x) b = (evaluated u c).val i ((u i).map x) b +
        ∑ l, (u i).C.d (fun q => Y.val i q (l,b)) ((u i).map x) l := by
    refine ((hr i b).equation ((u i).map x)).trans (congrArg₂ (· + ·)
      (congrFun (evaluated_val u c i b) _).symm (Finset.sum_congr rfl fun l _ => ?_))
    rw [evaluated_val u _ i (l,b)]
  have hs (i : ι) := (hu i).bounds (u i).s
  exact ⟨(frame_row hs (.inl ⟨rfl,rfl⟩) _ _ _ he (six_finite u hu) (slope_finite u hu)
      (fun i => hG.1.lt_top (ht i)) fun i => hY.1.lt_top (ht i)).trans (hG.1.add hY.1),
    (frame_row hs (.inr ⟨rfl,rfl⟩) _ _ _ he (six_finite u hu) (slope_finite u hu)
      (fun i => hG.2.lt_top (ht i)) fun i => hY.2.lt_top (ht i)).trans (hG.2.add hY.2)⟩

end Tables

/-- The bound of the unknown on all leaves with a small parameter. The threshold and the constant
depend only on the constants of the family. -/
theorem small_row (Λ : SpatialConstants) : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ 1, x.η ≤ η₀ →
      x.jets 6 0 (temporalVector x.C) + (x.jets 2 1 (temporalVector x.C) +
        x.jets 3 1 (temporalVector x.C)) ≤ ENNReal.ofReal (c * x.η) * x.Q 1 := by
  let U (x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ 1) := x.toSpatialLeaf
  have hU (x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ 1) : (U x).Temporal := x.temporal
  obtain ⟨K,hK,hb⟩ := (gradient_row U hU).1.bound
  have hK₀ : 0 < K := one_pos.trans_le hK
  let V (x : {x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ 1 // x.η ≤ (2 * K)⁻¹}) := U x.1
  have hV (x : {x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ 1 // x.η ≤ (2 * K)⁻¹}) : (V x).Temporal := hU x.1
  let T (x : {x : TemporalLeaf.{u₁,u₂,u₃,u₄} Λ 1 // x.η ≤ (2 * K)⁻¹}) : ℝ≥0∞ :=
    ENNReal.ofReal (V x).η * (V x).Q 1
  have hX : X V ≲ T := .of_real (2 * K) fun x => by
    have hs : ENNReal.ofReal K * (ENNReal.ofReal (V x).η * X V x) ≤ X V x / 2 := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hK₀.le,ENNReal.div_eq_inv_mul]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_inv_of_pos zero_lt_two]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left x.2 hK₀.le).trans_eq ?_)
      field_simp
    have h := absorb_half (slope_finite V hV x) (a := ENNReal.ofReal K * T x)
      ((hb x.1).trans ((mul_add _ _ _).trans_le (add_le_add_right hs _)))
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_assoc]
  have ht : total V ≲ T := (Dominated.refl T).add (.le_of (fun x => N_mul V x _) hX)
  obtain ⟨c,hc,h⟩ := (((vector_six V hV).trans hX).add
    (hX.add ((gradient_row V hV).2.trans ht))).bound
  refine ⟨(2 * K)⁻¹,by positivity,inv_le_one_of_one_le₀ (by linarith),c,hc,fun x hx => ?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans hc),mul_assoc]
  exact h ⟨x,hx⟩

end TemporalEnergy

/-- **Lemma** `st:fd176-1:energy`. The threshold `η₀` and the constant depend only on the given
`C₀` and `C_sc`. The constants `C_j` have no role at order one. -/
theorem temporal_first {C₀ Cs : ℝ} (h₀ : 1 ≤ C₀) (hs : 1 ≤ Cs) : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {Λ : SpatialConstants} (D : TemporalModel.{u₁,u₂,u₃,u₄} Λ 1),
      Λ.zero = C₀ → Λ.scalar = Cs → D.η ≤ η₀ →
        D.h.sizeV D.K (temporalVector D.C) 1 ≤
          ENNReal.ofReal (c * D.η) * D.h.sizeQ D.K D.B D.η 1 1 := by
  let Λ₁ : SpatialConstants := ⟨C₀,C₀,Cs,fun _ => 1,h₀,h₀,hs,fun _ => le_rfl⟩
  obtain ⟨η₀,hη,hη',c,hc,h⟩ := TemporalEnergy.small_row.{u₁,u₂,u₃,u₄} Λ₁
  refine ⟨η₀,hη,hη',2 * c,by linarith,fun {Λ} D hz hs' hD => ?_⟩
  have F : TemporalDatum D.h D.K D.chart D.B Λ₁ 1 D.η :=
    D.temporal.congr hz.symm rfl hs'.symm fun i h₁ h₂ => absurd h₂ (not_lt.mpr h₁)
  let D' : TemporalModel.{u₁,u₂,u₃,u₄} Λ₁ 1 :=
    ⟨⟨D.C,D.h,D.K,D.chart,D.B,D.η,F.toSpatialDatum⟩,F⟩
  let v := temporalVector D.C
  let B : ℝ≥0∞ := ENNReal.ofReal (c * D.η) * D.h.sizeQ D.K D.B D.η 1 1
  have hb (s : D.K.interval) : (D.h.over D.K).slice 6 (jet D.C 0 v) s +
      ((D.h.over D.K).slice 2 (jet D.C 1 v) s + (D.h.over D.K).slice 3 (jet D.C 1 v) s) ≤ B :=
    h (D'.leafAt s) hD
  have hJ : volume D.K.interval.carrier ≤ 1 := (measure_mono D.K.subset).trans D.h.length
  have h₆ := (D.h.over D.K).mixed_le hJ 2 6 (U := jet D.C 0 v) fun s =>
    le_self_add.trans (hb s)
  have h₂₃ := (D.h.over D.K).mixedMeet_le hJ 2 (ps := [2,3])
    (U := jet D.C 1 v) fun s =>
      (congrArg (_ + ·) (add_zero _)).trans_le (le_add_self.trans (hb s))
  refine (add_le_add h₆ h₂₃).trans_eq ?_
  rw [← two_mul,mul_assoc 2 c,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_assoc]

end Curvature.Recovery
