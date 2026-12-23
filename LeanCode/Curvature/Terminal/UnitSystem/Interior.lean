import Curvature.Terminal.Comparability
import Curvature.Terminal.UnitSystem.Localized
import Curvature.Terminal.UnitSystem.Products

/-!
# The interior estimate for the columns

Step 2 of `st:terminal-all:elliptic-step`. A single finite list of
products and one constant serve for all columns and all words of length
`m`. The derivative of order `m+1` of a column on the inner ball is
bounded by the curvature of order `m`, by the products and by the column
at order `m` divided by the distance of the radii.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Harmonic.ExteriorChart.Orders (Terms Valid Box cost cost_nonneg)
open Calculus.ProductDerivative (Index Field Word Data Expression ordered)
open Conversion (Mixed)
open RadialCutoff (c₀ c₀_ge)
open RicciCoordinates (part)
open Weighted (StringIndex vol)

/-- One list and one constant for all errors of order `m`. -/
theorem errors_uniform (m : ℕ) : ∃ (L : Terms) (B : ℝ), 0 ≤ B ∧ Valid (m+2) L ∧
    ∀ {O : Set X} {A K : Field} {x : X}, Data O A K → x ∈ O → Box A x 2 →
      (∀ a b, |A x a b| ≤ 2) → ∀ (c : Column) (I : Word), I.length = m →
        |divergenceWord c I A K x| ≤ B * cost L A K x ∧
          ∀ a b, |curlWord c a b I A K x| ≤ B * cost L A K x := by
  let U : (Column × StringIndex m) × Option (Spatial × Spatial) → Expression := fun i =>
    i.2.elim (divergenceWord i.1.1 (List.ofFn i.1.2))
      fun p => curlWord i.1.1 p.1 p.2 (List.ofFn i.1.2)
  have hU (i) : Mixed (m+2) 2 (U i) := by
    obtain ⟨⟨c,σ⟩,p⟩ := i
    cases p with
    | none =>
      exact (Mixed.base (divergenceWord_expansion c _)).cast (by rw [List.length_ofFn])
    | some p =>
      exact (Mixed.base (curlWord_expansion c p.1 p.2 _)).cast (by rw [List.length_ofFn])
  obtain ⟨L,B,hB,hL,hb⟩ := Mixed.uniform hU
  refine ⟨L,B,hB,hL,fun {O A K x} hD hx hi ha c I hI => ?_⟩
  subst hI
  have he : List.ofFn I.get = I := List.ofFn_get I
  refine ⟨?_,fun a b => ?_⟩
  · have h := hb ((c,I.get),none) hD hx hi ha
    change |divergenceWord c (List.ofFn I.get) A K x| ≤ _ at h
    rwa [he] at h
  · have h := hb ((c,I.get),some (a,b)) hD hx hi ha
    change |curlWord c a b (List.ofFn I.get) A K x| ≤ _ at h
    rwa [he] at h

theorem entry_two {B : Block} (h : ‖B - 1‖ ≤ 1) (a b : Spatial) : |B a b| ≤ 2 := by
  have h₁ : |(1 : Block) a b| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  have h₂ := (entry_norm (B - 1) a b).trans h
  rw [show B a b = (B - 1) a b + (1 : Block) a b by rw [Matrix.sub_apply]; ring]
  linarith [abs_add_le ((B - 1) a b) ((1 : Block) a b)]

theorem sum_length {ι : Type*} [Fintype ι] {μ : Measure X} {F : ι → X → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) :
    eLpNorm (fun x => ∑ i, |F i x|) 2 μ ≤ ∑ i, eLpNorm (F i) 2 μ := by
  have h := eLpNorm_sum_le (s := Finset.univ) (f := fun i x => ‖F i x‖) (p := 2)
    (fun i _ => (hF i).norm) (by norm_num)
  simp only [eLpNorm_norm] at h
  refine (le_of_eq ?_).trans h
  refine congrArg (eLpNorm · 2 μ) (funext fun x => ?_)
  simp [Finset.sum_apply]

theorem scale_length {μ : Measure X} {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm (fun x => c * f x) 2 μ ≤ ENNReal.ofReal c * eLpNorm f 2 μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
    rw [norm_mul,Real.norm_of_nonneg hc]) 2

/-- The interior estimate for all columns at order `m`. -/
theorem column_interior (m : ℕ) : ∃ (C : ℝ) (L : Terms), 1 ≤ C ∧ Valid (m+2) L ∧
    ∀ {A K : Field} {r : X → RIndex → ℝ}, Fields (ball 0 3) A K r →
      (∀ x ∈ ball (0:X) 3, ‖A x - 1‖ ≤ 1/4) → ∀ {s t : ℝ}, 0 < s → s < t → t ≤ 3 →
        ∀ (c : Column) (I : Word), I.length = m → ∀ a b : Spatial,
          eLpNorm (part a (ordered I ((column c b).value A K))) 2 (vol (Weighted.ball s)) ≤
            ENNReal.ofReal C *
              ((∑ l, eLpNorm (ordered I fun x => r x l) 2 (vol (Weighted.ball t))) +
                eLpNorm (cost L A K) 2 (vol (Weighted.ball t)) + ENNReal.ofReal (t-s)⁻¹ *
                  ∑ b, eLpNorm (ordered I ((column c b).value A K)) 2 (vol (Weighted.ball t))) := by
  obtain ⟨L,B,hB,hL,hb⟩ := errors_uniform m
  have hc₀ := c₀_ge
  refine ⟨72*c₀*(B+2),L,?_,hL,?_⟩
  · nlinarith [mul_nonneg (zero_le_one.trans hc₀) hB]
  intro A K r h hA s t hs hst ht c I hI a b
  have hO := ball_subset_ball (x := (0:X)) ht
  have hb' : vol (Weighted.ball t) = volume.restrict (ball (0:X) t) :=
    congrArg volume.restrict (ball_eq t)
  have hD := h.data
  have hinv (x : X) (hx : x ∈ ball (0:X) 3) : ‖(A x)⁻¹ - 1‖ ≤ 1/2 := by
    have hu : IsUnit (A x).det := isUnit_iff_ne_zero.mpr (hD.positive x hx).det_pos.ne'
    refine (inverse_bound hu (hA x hx)).trans ?_
    linarith [hA x hx]
  let P (x : X) : ℝ := (B+2) * ((∑ l, |ordered I (fun y => r y l) x|) + cost L A K x)
  have hbound (x : X) (hx : x ∈ ball (0:X) 3) :
      |divergenceWord c I A K x| ≤ B * cost L A K x ∧
        ∀ a b, |curlWord c a b I A K x| ≤ B * cost L A K x :=
    hb hD hx (entry_two ((hinv x hx).trans (by norm_num)))
      (entry_two ((hA x hx).trans (by norm_num))) c I hI
  have hterm (x : X) (l : RIndex) : |ordered I (fun y => r y l) x| ≤
      ∑ l, |ordered I (fun y => r y l) x| :=
    Finset.single_le_sum (f := fun l => |ordered I (fun y => r y l) x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hmain (x : X) (α : ℝ) (hα : |α| ≤ 2) (l : RIndex) (q : ℝ)
      (hq : |q| ≤ B * cost L A K x) : |α * ordered I (fun y => r y l) x + q| ≤ P x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h₁ := mul_le_mul hα (hterm x l) (abs_nonneg _) zero_le_two
    have h₂ := (abs_nonneg _).trans (hterm x l)
    have h₃ := mul_nonneg hB h₂
    have h₄ := cost_nonneg L A K x
    change _ ≤ (B+2) * ((∑ l, |ordered I (fun y => r y l) x|) + cost L A K x)
    linarith
  have hsource : |(source c).1| ≤ 2 := by cases c <;> simp [source]
  have hrot (a b : Spatial) : |(rotation c a b).1| ≤ 2 := by cases c <;> simp [rotation]
  have hV (b : Spatial) : ContDiffOn ℝ ∞ (ordered I ((column c b).value A K)) (ball 0 3) :=
    ordered_smooth hD.openSet (h.column_smooth c b) I
  have hr (l : RIndex) : ContDiffOn ℝ ∞ (ordered I fun y => r y l) (ball 0 3) :=
    ordered_smooth hD.openSet (h.smooth l) I
  have hgrad := localized_gradient (V := fun b => ordered I ((column c b).value A K)) hs hst
    (hD.inverse.mono hO) (fun x hx => hinv x (hO hx)) (fun b => (hV b).mono hO)
    (fun x hx => h.divergence_word c I (hO hx)) (fun x hx a b => h.curl_word c a b I (hO hx))
    (P := P) (fun x hx => hmain x _ hsource _ _ (hbound x (hO hx)).1)
    (fun x hx a b => hmain x _ (hrot a b) _ _ ((hbound x (hO hx)).2 a b))
  refine (inner_gradient (V := fun b => ordered I ((column c b).value A K)) hs hst
    (fun b x hx => ordered_diff hD.openSet (h.column_smooth c b) I (hO hx)) a b).trans
    (hgrad.trans ?_)
  rw [hb']
  have hm {f : X → ℝ} (hf : ContinuousOn f (ball 0 3)) :
      AEStronglyMeasurable f (volume.restrict (ball (0:X) t)) :=
    (hf.mono hO).aestronglyMeasurable measurableSet_ball
  have hsum : ContinuousOn (fun x => ∑ l, |ordered I (fun y => r y l) x|) (ball (0:X) 3) :=
    continuousOn_finsetSum _ fun l _ => (hr l).continuousOn.abs
  have hcost := cost_continuous hD L
  have hS : ContinuousOn (fun x => ∑ b, |ordered I ((column c b).value A K) x|) (ball (0:X) 3) :=
    continuousOn_finsetSum _ fun b _ => (hV b).continuousOn.abs
  have hd : 0 ≤ (t-s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hst.le)
  have e₁ : eLpNorm P 2 (volume.restrict (ball (0:X) t)) ≤ ENNReal.ofReal (B+2) *
      ((∑ l, eLpNorm (ordered I fun x => r x l) 2 (volume.restrict (ball (0:X) t))) +
        eLpNorm (cost L A K) 2 (volume.restrict (ball (0:X) t))) := by
    refine (scale_length (by positivity)).trans (mul_le_mul_right ?_ _)
    exact (eLpNorm_add_le (hm hsum) (hm hcost) (by norm_num)).trans
      (add_le_add (sum_length fun l => hm (hr l).continuousOn) le_rfl)
  have e₂ : eLpNorm (fun x => (t-s)⁻¹ * ∑ b, |ordered I ((column c b).value A K) x|) 2
      (volume.restrict (ball (0:X) t)) ≤ ENNReal.ofReal (t-s)⁻¹ *
        ∑ b, eLpNorm (ordered I ((column c b).value A K)) 2 (volume.restrict (ball (0:X) t)) :=
    (scale_length hd).trans
      (mul_le_mul_right (sum_length fun b => hm (hV b).continuousOn) _)
  have hP : ContinuousOn P (ball (0:X) 3) := (hsum.add hcost).const_mul _
  have e₃ := (eLpNorm_add_le (hm hP) (hm (hS.const_mul (t-s)⁻¹)) (by norm_num)).trans
    (add_le_add e₁ e₂)
  refine (mul_le_mul_right e₃ _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 72*c₀),mul_assoc]
  refine mul_le_mul_right ?_ _
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (B+2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans ?_ (mul_add (ENNReal.ofReal (B+2)) _ _).ge
  exact add_le_add (le_refl _) (le_mul_of_one_le_left zero_le h₁)

end Curvature.Terminal.UnitSystem
