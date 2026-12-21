import Curvature.Harmonic.Exterior.Induction.Bounds
import Curvature.Harmonic.Exterior.Induction.Weights

/-!
# Controlling the nonlinear error products

Only a product of an order-one and an order-zero component at n = 2
uses the unknown highest derivative norm. All other terms are bounded
on the unbounded end before inserting the cutoff. The bounds retain
each occurrence of a repeated factor.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Induction

open Calculus.ProductDerivative (Component Factor Field Word ordered)
open Weighted (exterior vol)

variable {G J : Field} {n : ℕ} {r B H : ℝ} {θ : X → ℝ} {l : List Factor}

private theorem holder {μ : Measure X} {p q s : ℝ≥0∞} [ENNReal.HolderTriple p q s]
    {u v : X → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    {A B : ℝ} (ha : 0 ≤ A) (h₁ : eLpNorm u p μ ≤ ENNReal.ofReal A)
    (h₂ : eLpNorm v q μ ≤ ENNReal.ofReal B) :
    eLpNorm (u*v) s μ ≤ ENNReal.ofReal (A*B) := by
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := s) hv hu).trans
    (mul_le_mul' h₁ h₂)

private theorem pair_eq (G J : Field) (a b : Factor) :
    product G J [a,b] = a.value G J * b.value G J := by
  funext x
  simp [product]

theorem Lower.long_product (h : Lower G J n r B) (a : Factor) (ha : a.degree ≤ n)
    (k : List Factor) (hk : ∀ b ∈ k, b.degree + 2 ≤ n) :
    eLpNorm (product G J (a::k)) 2 (vol (exterior (r+1))) ≤
      ENNReal.ofReal (B ^ (a::k).length) := by
  have hb := zero_le_one.trans h.one
  induction k with
  | nil =>
    have he : product G J [a] = a.value G J := by funext x; simp [product]
    simpa only [he,List.length_singleton,pow_one] using h.two a ha
  | cons b k ih =>
    have he : product G J (a::b::k) = b.value G J * product G J (a::k) := by
      funext x
      simp only [product,List.map_cons,List.prod_cons,Pi.mul_apply]
      ring
    rw [he,List.length_cons,pow_succ',ENNReal.ofReal_mul hb]
    exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 (h.product_measurable (a::k))
      (b.value G J)).trans (mul_le_mul' (h.sup b (hk b (List.mem_cons_self ..)))
        (ih fun c hc => hk _ (List.mem_cons_of_mem _ hc)))

theorem Lower.higher (h : Lower G J n r B) (hn : 3 ≤ n)
    (hd : (l.map Factor.degree).sum = n+1) (hl : 2 ≤ l.length) :
    eLpNorm (product G J l) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal (B ^ l.length) := by
  rcases order_higher hn hd hl with ⟨a,k,hp,ha,hk⟩|⟨a,b,hp,ha,hb⟩
  · rw [product_perm G J hp,hp.length_eq]
    exact h.long_product a ha k hk
  · letI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    rw [product_perm G J hp,hp.length_eq,pair_eq,show [a,b].length = 2 from rfl,sq]
    exact holder (h.measurable a) (h.measurable b) (zero_le_one.trans h.one)
      (h.four a ha) (h.four b hb)

theorem Lower.triple (h : Lower G J 2 r B) (a b c : Factor)
    (ha : a.degree = 1) (hb : b.degree = 1) (hc : c.degree = 1) :
    eLpNorm (product G J [a,b,c]) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal (B ^ 3) := by
  letI : ENNReal.HolderTriple 6 6 3 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  letI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hB := zero_le_one.trans h.one
  have he : product G J [a,b,c] = a.value G J * (b.value G J * c.value G J) := by
    funext x
    simp [product]
  rw [he,show B ^ 3 = B * (B * B) by ring]
  exact holder (h.measurable a) ((h.measurable b).mul (h.measurable c)) hB
    (h.six a (by omega)) (holder (h.measurable b) (h.measurable c) hB
      (h.six b (by omega)) (h.six c (by omega)) (s := 3))

theorem Lower.cut_pair (h : Lower G J 2 r B) (hθ : Cutoff r θ) (hH : 0 ≤ H)
    (hh : Highest G J 2 θ H) (a b : Factor) (ha : a.degree = 2) (hb : b.degree = 1) :
    eLpNorm (θ * product G J [a,b]) 2 volume ≤
      ENNReal.ofReal (absorptionConstant * B ^ 2 * Real.sqrt (1 + H)) := by
  letI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hB := h.one
  have hc := absorptionConstant_ge
  have h₃ := h.three hθ hH hh a ha
  rw [cutoff_restrict hθ] at h₃ ⊢
  rw [pair_eq,← mul_assoc,show absorptionConstant * B ^ 2 * Real.sqrt (1 + H) =
    absorptionConstant * B * Real.sqrt (1 + H) * B by ring]
  exact holder ((hθ.finite (h.smooth a)).restrict _).1 (h.measurable b) (by positivity)
    h₃ (h.six b (by omega))

theorem Lower.cut_product (h : Lower G J n r B) (hθ : Cutoff r θ) (hH : 0 ≤ H)
    (hh : Highest G J n θ H) (hn : 2 ≤ n)
    (hd : (l.map Factor.degree).sum = n+1) (hl : 2 ≤ l.length) :
    eLpNorm (θ * product G J l) 2 volume ≤
      ENNReal.ofReal (absorptionConstant * B ^ l.length * Real.sqrt (1 + H)) := by
  have hB := h.one
  have hc := absorptionConstant_ge
  have hs : 1 ≤ Real.sqrt (1 + H) := Real.one_le_sqrt.mpr (by linarith)
  have he : B ^ l.length ≤ absorptionConstant * B ^ l.length * Real.sqrt (1 + H) :=
    (le_mul_of_one_le_left (by positivity) hc).trans
      (le_mul_of_one_le_right (by positivity) hs)
  rcases hn.eq_or_lt with hn|hn
  · subst n
    rcases order_two hd hl with ⟨a,b,hp,ha,hb⟩|⟨a,b,c,hl',ha,hb,hc'⟩
    · rw [product_perm G J hp,hp.length_eq]
      exact h.cut_pair hθ hH hh a b ha hb
    · apply (cutoff_bound hθ _ _).trans
      apply le_trans _ (ENNReal.ofReal_le_ofReal he)
      rw [hl']
      exact h.triple a b c ha hb hc'
  · exact (cutoff_bound hθ _ _).trans ((h.higher hn hd hl).trans (ENNReal.ofReal_le_ofReal he))

end Curvature.Harmonic.ExteriorChart.Induction
