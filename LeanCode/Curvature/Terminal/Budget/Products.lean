import Curvature.Terminal.Budget.Weighted
import Curvature.Harmonic.Exterior.Orders.Majorant

/-!
# Products of the first-order array on the whole space

For `st:a2-reference-data:budget`. All products of degree `a+2` with
`a ≤ m` use one scale `R` with `A R^{2m} = M_m` and `A = min(B,M_m)`.
A product with one factor is a derivative of order at most `m+1`. The
bounds are uniform over the balls, and the balls exhaust the space.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Budget

open Harmonic (X)
open Sobolev (directional axis)
open Weighted (unweightedNorm vol)
open Calculus.ProductDerivative (Component Factor Term Expression Data HasExpansion total)
open Harmonic.ExteriorChart (product)
open Harmonic.ExteriorChart.Orders (Box coefficient_bound)
open Interpolation (Input)

/-- The balls of integer radius determine the norm on the whole space. -/
theorem norm_le_of_balls {f : X → ℝ} {C : ℝ≥0∞}
    (h : ∀ n : ℕ, eLpNorm f 2 (vol (Weighted.ball ((n:ℝ)+1))) ≤ C) : eLpNorm f 2 volume ≤ C := by
  have hu : (⋃ n : ℕ, (Weighted.ball ((n:ℝ)+1) : Set X)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n,show ‖x‖ < (n:ℝ)+1 by linarith⟩
  have hm : Monotone fun n : ℕ => (Weighted.ball ((n:ℝ)+1) : Set X) := by
    intro n l hn x hx
    have hc : (n:ℝ) ≤ l := Nat.cast_le.mpr hn
    exact lt_of_lt_of_le (show ‖x‖ < (n:ℝ)+1 from hx) (by linarith)
  have hs (S : Set X) : eLpNorm f 2 (volume.restrict S) ^ 2 = ∫⁻ x in S, ‖f x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume.restrict S) (p := 2)
      two_ne_zero
  apply Weighted.le_of_sq_eNorm
  rw [← Measure.restrict_univ (μ := (volume : Measure X)),hs,← hu,
    setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun n => ?_
  rw [← hs]
  exact pow_le_pow_left₀ zero_le (h n) 2

private theorem length_le_degree (l : List Factor) :
    l.length ≤ (l.map Factor.degree).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,Factor.degree]
    omega

/-- All products of degree at most `m+2` through one scale. -/
theorem product_size (m : ℕ) {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {g k : BilinearField 𝓘(ℝ,X) X}, Data univ (components g) (components k) →
      coordinateSize g k 0 ≤ ENNReal.ofReal B → coordinateSize g k m < ⊤ →
      ∀ a ≤ m, ∀ l : List Factor, 1 ≤ l.length → (l.map Factor.degree).sum = a+2 →
        eLpNorm (product (components g) (components k) l) 2 volume ≤
          ENNReal.ofReal C * coordinateSize g k m := by
  obtain ⟨hs,C,hC,hI⟩ := Interpolation.interpolation m
  have hC₀ := zero_le_one.trans hC
  have hB₀ := zero_le_one.trans hB
  refine ⟨C*B^(m+1),one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hB),?_⟩
  intro g k hD h₀ hf a ha l hl hd
  let G := components g
  let K := components k
  have hg : ContDiff ℝ ∞ G := contDiffOn_univ.mp hD.metric
  have hk : ContDiff ℝ ∞ K := contDiffOn_univ.mp hD.second
  let Y := (coordinateSize g k m).toReal
  have hY : coordinateSize g k m = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hf.ne).symm
  have hY₀ : 0 ≤ Y := ENNReal.toReal_nonneg
  let A := min B Y
  have hA : 0 ≤ A := le_min hB₀ hY₀
  have hz : A = 0 → Y = 0 := by
    intro h
    rcases min_choice B Y with he | he
    · exact absurd (he.symm.trans h) (by linarith)
    · exact he.symm.trans h
  have h₁ : m = 0 → Y = A := by
    intro hm
    refine (min_eq_right ?_).symm
    subst hm
    exact ENNReal.toReal_le_of_le_ofReal hB₀ h₀
  obtain ⟨R,hR,he⟩ := hs A Y hA (min_le_right _ _) hz h₁
  have hR₀ := zero_le_one.trans hR
  have hlow : coordinateSize g k 0 ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_min]
    exact le_min h₀ ((coordinateSize_mono g k (Nat.zero_le m)).trans_eq hY)
  have hin (c : Component) (ρ : ℝ) : Input m A R ρ 1 (c.value G K) := by
    refine ⟨.inl rfl,⟨univ,isOpen_univ,subset_univ _,hD.factor_smooth ⟨c,[]⟩⟩,?_,?_⟩
    · exact (component_size hg hk c 0 ρ).trans hlow
    · rw [he]
      exact (component_size hg hk c m ρ).trans_eq hY
  have hpow {q : ℕ} (hq : q ≤ 2*m) : A * R^q ≤ Y :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hq) hA).trans_eq he
  rw [hY,← ENNReal.ofReal_mul (by positivity)]
  refine norm_le_of_balls fun n => ?_
  have hρ : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨-,hone,hprod⟩ := hI A R ((n:ℝ)+1) hA hR hρ
  rcases hl.eq_or_lt with h | h
  · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp h.symm
    have hw : b.word.length = a+1 := by
      simpa [Factor.degree] using hd
    have hb := (hone 1 _ (hin b.component _) (a+1) b.word (by omega)).1 (by omega)
    have hv : product G K [b] = directional (b.word.map axis) (b.component.value G K) := by
      funext x
      exact mul_one _
    change eLpNorm (product G K [b]) 2 _ ≤ _
    rw [hv]
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hpow (by omega)).trans ?_) hC₀
    exact le_mul_of_one_le_left hY₀ (one_le_pow₀ hB)
  · have hb := hprod a ha l.length h (fun _ => 1) (fun i => (l.get i).word.length)
      (fun i => (l.get i).component.value G K) (fun i => (l.get i).word)
      (fun i => hin _ _) (fun i => (Nat.zero_add _).symm)
      ((Fin.sum_univ_fun_getElem l Factor.degree).trans hd)
    have hv : product G K l = fun x => ∏ i : Fin l.length,
        directional ((l.get i).word.map axis) ((l.get i).component.value G K) x := by
      funext x
      exact (Fin.prod_univ_fun_getElem l fun b => b.value G K x).symm
    change eLpNorm (product G K l) 2 _ ≤ _
    rw [hv]
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlen : l.length - 1 ≤ m+1 := by
      have := (length_le_degree l).trans_eq hd
      omega
    have hAp : A^l.length = A^(l.length-1) * A := by
      rw [← pow_succ]
      congr 1
      omega
    have hAB : A^(l.length-1) ≤ B^(m+1) :=
      (pow_le_pow_left₀ hA (min_le_left _ _) _).trans (pow_le_pow_right₀ hB hlen)
    calc C * A^l.length * R^(2*a-1) = C * (A^(l.length-1) * (A * R^(2*a-1))) := by
          rw [hAp]; ring
      _ ≤ C * (B^(m+1) * Y) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀
          exact mul_le_mul hAB (hpow (by omega)) (by positivity) (by positivity)
      _ = C * B^(m+1) * Y := by ring

/-- An expansion of degree at most `m+2` with at least one factor. -/
theorem expansion_size {m : ℕ} {B : ℝ} (hB : 1 ≤ B) {a : ℕ} (ha : a ≤ m) {u : Expression}
    (hu : HasExpansion (a+2) 1 u) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {g k : BilinearField 𝓘(ℝ,X) X}, Data univ (components g) (components k) →
      (∀ x, Box (components g) x 2) →
      coordinateSize g k 0 ≤ ENNReal.ofReal B → coordinateSize g k m < ⊤ →
        eLpNorm (u (components g) (components k)) 2 volume ≤
          ENNReal.ofReal C * coordinateSize g k m := by
  obtain ⟨C,hC,hp⟩ := product_size m hB
  obtain ⟨l,hl,he⟩ := hu
  suffices H : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {g k : BilinearField 𝓘(ℝ,X) X},
      Data univ (components g) (components k) → (∀ x, Box (components g) x 2) →
      coordinateSize g k 0 ≤ ENNReal.ofReal B → coordinateSize g k m < ⊤ →
        eLpNorm (total l (components g) (components k)) 2 volume ≤
          ENNReal.ofReal C' * coordinateSize g k m by
    obtain ⟨C',hC',H⟩ := H
    refine ⟨C',hC',fun {g k} hD hb h₀ hf => ?_⟩
    have hh : u (components g) (components k) = total l (components g) (components k) :=
      funext fun x => he hD (mem_univ x)
    rw [hh]
    exact H hD hb h₀ hf
  clear he
  induction l with
  | nil =>
    refine ⟨0,le_rfl,fun _ _ _ _ => ?_⟩
    have hz : total [] = 0 := rfl
    rw [hz]
    simp
  | cons t l ih =>
    obtain ⟨C',hC',H⟩ := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨b,hb,hb'⟩ := coefficient_bound t.coeff (zero_le_two (α := ℝ))
    obtain ⟨hd,hn⟩ := hl t List.mem_cons_self
    refine ⟨b*C+C',by positivity,fun {g k} hD hbox h₀ hf => ?_⟩
    have hc₁ : Continuous (t.value (components g) (components k)) :=
      continuousOn_univ.mp (hD.term_smooth t).continuousOn
    have hc₂ : Continuous (total l (components g) (components k)) :=
      continuousOn_univ.mp (hD.total_smooth l).continuousOn
    rw [Calculus.ProductDerivative.total_cons]
    refine (eLpNorm_add_le hc₁.aestronglyMeasurable hc₂.aestronglyMeasurable
      one_le_two).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hC',add_mul]
    refine add_le_add ?_ (H hD hbox h₀ hf)
    have hv : eLpNorm (t.value (components g) (components k)) 2 volume ≤
        ENNReal.ofReal b * eLpNorm (product (components g) (components k) t.factors) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
      change ‖_ * _‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb' _ fun i => hbox x i.1 i.2) (norm_nonneg _)
    rw [ENNReal.ofReal_mul hb,mul_assoc]
    exact hv.trans (mul_le_mul_right (hp hD h₀ hf a ha t.factors hn hd) _)

end Curvature.Terminal.Budget
