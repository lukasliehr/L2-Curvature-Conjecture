import Curvature.Recovery.Datum.ConnectionPair
import Curvature.Recovery.Datum.EntryProducts
import Curvature.Recovery.Remainder.Skew

/-!
# The contracted quadratic generators

Lemma `st:fd178-1:quadratic-Q`. A generator in (Q) is a sum of at most three contractions of two
gradients with constant skew matrices and of three error products. The skew coarea lemma bounds each
contraction by `P_h Z_s`. The errors are bounded by the mixed product estimate, by `K₀ N_m` for
`h = 0` and by `η H_{h-1} H_{s+1}` for `h ≥ 1`. The cap product estimate gives `C η Y_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open Generators (SecondInput contractions)
open LapseWords (dW)
open Optical.FixedFace (Dominated)

variable {κ : ForcingConstants} {m : ℕ}

/-! ### Finite sums and targets -/

section Single

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- The norm in `L²(dV)` of a scalar for the restriction of the volume to the cut -/
theorem bulk_scalar {f : x.M → ℝ} (hf : Measurable f) : x.leaves.bulk (single f) = eLpNorm f 2
    ((x.P.slab.slabVolume x.P.long).restrict (x.t ⁻¹' Icc x.K.left x.K.right)) :=
  (x.P.slab.bulk_over x.P.long (K := x.K) (measurable_pi_iff.mpr fun _ => hf)).trans
    (eLpNorm_congr_norm_ae (.of_forall fun y =>
      (congrArg norm (single_length f y)).trans (norm_abs_eq_norm _)))

/-- The triangle inequality in `L²(dV)` for a finite sum -/
theorem bulk_finset {ι : Type*} (s : Finset ι) {F : ι → x.M → ℝ} (hF : ∀ i, Measurable (F i)) :
    x.leaves.bulk (single fun p => ∑ i ∈ s, F i p) ≤ ∑ i ∈ s, x.leaves.bulk (single (F i)) := by
  rw [x.bulk_scalar (Finset.measurable_sum _ fun i _ => hF i)]
  simp only [x.bulk_scalar (hF _)]
  have h := eLpNorm_sum_le (μ := (x.P.slab.slabVolume x.P.long).restrict
    (x.t ⁻¹' Icc x.K.left x.K.right)) (p := 2) (s := s) (f := F)
    (fun i _ => (hF i).aestronglyMeasurable) one_le_two
  refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f 2 _) (funext fun p => ?_))) h
  exact (Finset.sum_apply p _ _).symm

variable {x} in
theorem scalar_measurable {f : x.M → ℝ} (hf : SmoothScalar x.I f) : Measurable f :=
  hf.mdifferentiable.continuous.measurable

/-- The triangle inequality in `L²(dV)` for smooth scalars -/
theorem bulk_sum {ι : Type*} [Fintype ι] {F : ι → x.M → ℝ} (hF : ∀ i, SmoothScalar x.I (F i)) :
    x.leaves.bulk (single fun p => ∑ i, F i p) ≤ ∑ i, x.leaves.bulk (single (F i)) :=
  x.bulk_finset Finset.univ fun i => scalar_measurable (hF i)

variable {x}

theorem targets_smooth {j : ℕ} {ψ : x.M → ℝ} (h : ψ ∈ x.targets j) : SmoothScalar x.I ψ := by
  obtain ⟨W,l,α,β,⟨-,rfl⟩ | ⟨-,rfl⟩ | ⟨-,rfl⟩⟩ := h
  exacts [dW_smooth x.C W (x.smooth_B' (l,α,β)),dW_smooth x.C W (x.smooth_A (l,α,β)),
    dW_smooth x.C W (x.smooth_TB (l,α,β))]

/-- The gradient of a target is an entry of `d^(s+2) B`, of `d^(s+1) A` or of `d^(s+1) TB`. -/
theorem target_entry {s : ℕ} {ψ : x.M → ℝ} (h : ψ ∈ x.targets s) (ν : Fin 3) :
    (∀ p, |x.C.d ψ p ν| ≤ arrayNorm (jet x.C (s + 1 + 1) x.B' p)) ∨
      (∀ p, |x.C.d ψ p ν| ≤ arrayNorm (jet x.C (s + 1) x.A p)) ∨
        ∀ p, |x.C.d ψ p ν| ≤ arrayNorm (jet x.C (s + 1) x.TB p) := by
  obtain ⟨W,l,α,β,⟨hW,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · refine .inl fun p => ?_
    rw [← hW]
    exact word_le_jet x.C (ν :: W) x.B' p (l,α,β)
  · exact .inr (.inl fun p => word_le_jet x.C (ν :: W) x.A p (l,α,β))
  · exact .inr (.inr fun p => word_le_jet x.C (ν :: W) x.TB p (l,α,β))

/-- The skew coarea lemma for an entry of `d^h B` with its signed data. -/
theorem signed_term {h : ℕ} (hh : h ≤ m) (b : (Fin h → Fin 3) × Fin 3 × Fin 4 × Fin 4)
    {ψ : x.M → ℝ} (hψ : SmoothScalar x.I ψ) {Ω : Fin 3 → Fin 3 → ℝ} (hΩ : ∀ i j, Ω i j = -Ω j i)
    (hl : ∑ i, ∑ j, Ω i j ^ 2 ≤ 2) :
    x.leaves.bulk (single fun p => ∑ i, ∑ j,
      Ω i j * x.C.d (fun q => jet x.C h x.B' q b) p i * x.C.d ψ p j) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √κ.phase * √2) * (x.signed h *
          ⨆ y : FaceLabel, eLpNorm (x.Φ.sectionLength y.1 y.2.1 (single ψ)) 2 (x.face y)) := by
  obtain ⟨w,hw⟩ := x.datum.exists_data hh
  refine (x.skew_coarea_adapted (w b) hψ hΩ).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (by positivity))) (mul_le_mul_left ?_ _)
  · rwa [Fintype.sum_prod_type]
  · rw [signed,hw]
    exact Finset.single_le_sum (f := fun b => ENNReal.ofReal (w b).budget)
      (fun _ _ => zero_le) (Finset.mem_univ b)

end Single

/-! ### The budgets -/

theorem H_le_Z (x : ForcingModel.{u₁,u₂,u₃} κ m) (j : ℕ) : x.H' j ≤ x.Z j := le_add_self

theorem Z_le_Y (x : ForcingModel.{u₁,u₂,u₃} κ m) : x.Z m ≤ x.Y := le_add_self.trans le_self_add

/-- The cap product estimate for two factors bounded by `P + Z` with the orders `i₁ + i₂ = m`. -/
theorem Y_product {i₁ i₂ : ℕ} (hi : i₁ + i₂ = m) {f g : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞}
    (hf : ∀ x, f x ≤ x.signed i₁ + x.Z i₁) (hg : ∀ x, g x ≤ x.signed i₂ + x.Z i₂) :
    (fun x => f x * g x) ≲ fun x => x.eta * x.Y := by
  have h := budget_product (κ := κ) (m := m) (π := fun x : ForcingModel.{u₁,u₂,u₃} κ m => x)
    (F := fun r x => x.signed r + x.Z r) (j := m) (b := 2) (i := ![i₁,i₂])
    (fun r hr => (signed_lower hr).add (Z_lower hr))
    (fun x => ((x.D_le_H m).trans (x.H_le_Z m)).trans le_add_self) le_rfl one_le_two
    (by simpa [Fin.sum_univ_two] using hi.le) (a := ![f,g])
    (Fin.forall_fin_two.mpr ⟨.of_le hf,.of_le hg⟩)
  refine .le_of (fun x => ?_) (h.le_right fun x => ?_)
  · rw [Fin.prod_univ_two]
    exact le_rfl
  · rw [Nat.add_one_sub_one,pow_one]
    exact mul_le_mul_right (add_comm (x.signed m) _ ▸
      add_le_add (le_add_self (a := x.Z m) (b := x.X' m)) le_rfl) _

/-! ### The error products -/

/-- The mixed norm of the gradient of a target at order `s + 1 ≤ m` in `L^∞_t L⁶` -/
theorem target_six {s : ℕ} (hs : s + 1 ≤ m) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, ∀ ψ ∈ x.targets s, ∀ ν,
      x.leaves.mixed ⊤ 6 (single fun p => x.C.d ψ p ν) ≤ ENNReal.ofReal c * x.H' (s + 1) := by
  obtain ⟨c₁,h₁,hB⟩ := ((B_six.{u₁,u₂,u₃} (κ := κ) hs).time ⊤).bound
  obtain ⟨c₂,-,hA⟩ := ((A_six.{u₁,u₂,u₃} (κ := κ) hs).time ⊤).bound
  obtain ⟨c₃,-,hT⟩ := ((TB_six.{u₁,u₂,u₃} (κ := κ) hs).time ⊤).bound
  refine ⟨max c₁ (max c₂ c₃),h₁.trans (le_max_left _ _),fun x ψ hψ ν => ?_⟩
  have key {ι : Type} [Fintype ι] {U : x.M → ι → ℝ} (h : ∀ p, |x.C.d ψ p ν| ≤ arrayNorm (U p)) :
      x.leaves.mixed ⊤ 6 (single fun p => x.C.d ψ p ν) ≤ x.leaves.mixed ⊤ 6 U :=
    eLpNorm_mono_enorm fun s => eLpNorm_mono_real fun y => by
      rw [single_length,Real.norm_eq_abs,abs_abs]
      exact h _
  rcases target_entry hψ ν with h | h | h
  · exact (key h).trans ((hB x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (le_max_left _ _)) _))
  · exact (key h).trans ((hA x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _))) _))
  · exact (key h).trans ((hT x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans (le_max_right _ _))) _))

/-- The products of an error with the gradient of a target, from the two bounds for the errors -/
theorem error_products {s h : ℕ} (hm : s + h = m) (c₀ : ℝ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, ∀ ψ ∈ x.targets s, ∀ R : x.M → ℝ, SmoothScalar x.I R →
      (h = 0 → x.leaves.mixed 2 ⊤ (single R) ≤ x.P.slab.sizeK x.K x.B) →
      (1 ≤ h → x.leaves.mixed ⊤ 3 (single R) ≤ ENNReal.ofReal c₀ * (x.eta * x.H' (h - 1))) →
      ∀ ν, x.leaves.bulk (single fun p => R p * x.C.d ψ p ν) ≤
        ENNReal.ofReal c * (x.eta * x.Y) := by
  have hd {x : ForcingModel.{u₁,u₂,u₃} κ m} {ψ : x.M → ℝ} (hψ : ψ ∈ x.targets s) (ν : Fin 3) :
      Measurable fun p => x.C.d ψ p ν :=
    scalar_measurable ((targets_smooth hψ).directional (x.C.smooth ν.succ))
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · obtain ⟨c₁,-,ht⟩ := target_bounds.{u₁,u₂,u₃} κ m
    obtain rfl : s = m := by omega
    refine ⟨κ.low,κ.one_le_low,fun x ψ hψ R hR h₀ _ ν => ?_⟩
    have h₁ := x.scalar_pair (p₁ := ⊤) (p₂ := 2) (q₁ := 2) (q₂ := ⊤)
      (scalar_measurable hR) (hd hψ ν) (by simp) (.inl rfl) (.inr rfl) (by simp)
    have h₂ : x.leaves.mixed ⊤ 2 (single fun p => x.C.d ψ p ν) ≤ x.N s :=
      (x.leaves.mixed_entry_le (grad x.C (single ψ)) (ν,()) ⊤ 2).trans (ht x s le_rfl ψ hψ).1
    have h₃ : x.P.slab.sizeK x.K x.B ≤ ENNReal.ofReal κ.low * (x.eta * x.eta) := by
      refine ((le_add_self.trans le_self_add).trans le_self_add).trans
        (x.datum.remainder.trans_eq ?_)
      rw [ENNReal.ofReal_mul low_nonneg,sq,ENNReal.ofReal_mul x.datum.positive.le]
    refine (h₁.trans (mul_le_mul' ((h₀ rfl).trans h₃) h₂)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right (mul_le_mul' (mul_le_of_le_one_left' x.eta_le_one) ?_) _
    exact (x.N_le_H s).trans ((x.H_le_Z s).trans x.Z_le_Y)
  · obtain ⟨c₁,h₁,ht⟩ := target_six.{u₁,u₂,u₃} (κ := κ) (s := s) (m := m) (by omega)
    obtain ⟨c₂,h₂,hY⟩ := (Y_product.{u₁,u₂,u₃} (κ := κ) (i₁ := h - 1) (i₂ := s + 1) (m := m)
      (by omega) (f := fun x => x.H' (h - 1)) (g := fun x => x.H' (s + 1))
      (fun x => (x.H_le_Z _).trans le_add_self) fun x => (x.H_le_Z _).trans le_add_self).bound
    refine ⟨max 1 c₀ * c₁ * c₂,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_max_left _ _) h₁) h₂,fun x ψ hψ R hR _ h₃ ν => ?_⟩
    have h₀ : (0:ℝ) ≤ max 1 c₀ := zero_le_one.trans (le_max_left _ _)
    have h₄ := x.scalar_pair (p₁ := 3) (p₂ := 6) (q₁ := ⊤) (q₂ := ⊤)
      (scalar_measurable hR) (hd hψ ν)
      (Leafwise.exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (.inr rfl) (.inr rfl) (by simp)
    have h₅ : x.leaves.mixed ⊤ 3 (single R) ≤ ENNReal.ofReal (max 1 c₀) * x.H' (h - 1) :=
      (h₃ hh).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (mul_le_of_le_one_left' x.eta_le_one))
    calc x.leaves.bulk (single fun p => R p * x.C.d ψ p ν)
        ≤ (ENNReal.ofReal (max 1 c₀) * x.H' (h - 1)) * (ENNReal.ofReal c₁ * x.H' (s + 1)) :=
          h₄.trans (mul_le_mul' h₅ (ht x ψ hψ ν))
      _ = ENNReal.ofReal (max 1 c₀) * ENNReal.ofReal c₁ * (x.H' (h - 1) * x.H' (s + 1)) := by ring
      _ ≤ ENNReal.ofReal (max 1 c₀) * ENNReal.ofReal c₁ *
          (ENNReal.ofReal c₂ * (x.eta * x.Y)) := mul_le_mul_right (hY x) _
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg h₀ (zero_le_one.trans h₁)),ENNReal.ofReal_mul h₀]
        ring

/-! ### The generators -/

/-- The estimate for the second inputs of the order `s` -/
theorem contracted_row {s h : ℕ} (hm : s + h = m) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (x : ForcingModel.{u₁,u₂,u₃} κ m) (ψ F : x.M → ℝ), SecondInput x.C x.B.B m s ψ F →
      x.leaves.bulk (single F) ≤ ENNReal.ofReal c * (x.eta * x.Y) := by
  obtain ⟨c₁,-,hform⟩ := connection_pair.{u₁,u₂,u₃} κ m
  obtain ⟨c₂,h₂,ht⟩ := target_bounds.{u₁,u₂,u₃} κ m
  obtain ⟨c₃,h₃,hY⟩ := (Y_product.{u₁,u₂,u₃} (κ := κ) (i₁ := h) (i₂ := s) (m := m) (by omega)
    (f := fun x => x.signed h) (g := fun x => x.Z s) (fun _ => le_self_add)
    fun _ => le_add_self).bound
  obtain ⟨c₄,h₄,he⟩ := error_products.{u₁,u₂,u₃} (κ := κ) hm c₁
  set a : ℝ := 2 * √2 * Real.pi * √κ.phase * √2 with ha
  have ha₀ : 0 ≤ a := by positivity
  have hb₀ : 0 ≤ a * c₂ := mul_nonneg ha₀ (zero_le_one.trans h₂)
  have hc₀ : 0 ≤ a * c₂ * c₃ := mul_nonneg hb₀ (zero_le_one.trans h₃)
  refine ⟨3 * (a * c₂ * c₃) + 3 * c₄,by linarith,fun x ψ F hF => ?_⟩
  have hψ := x.second_input_target hF
  obtain ⟨G⟩ := hform x s h hm ψ F hF
  have hs := targets_smooth hψ
  have hd {f : x.M → ℝ} (hf : SmoothScalar x.I f) (i : Fin 3) :
      SmoothScalar x.I fun p => x.C.d f p i := hf.directional (x.C.smooth i.succ)
  have hB (k : Fin G.q) : SmoothScalar x.I fun q => jet x.C h x.B' q (G.entry k) :=
    x.smooth_B'.jet h (G.entry k)
  -- the two finite sums
  let T (k : Fin G.q) (p : x.M) : ℝ := ∑ i, ∑ j, G.Ω k i j *
    x.C.d (fun q => jet x.C h x.B' q (G.entry k)) p i * x.C.d ψ p j
  let E (ν : Fin 3) (p : x.M) : ℝ := G.R ν p * x.C.d ψ p ν
  have hT (k : Fin G.q) : SmoothScalar x.I (T k) := .sum _ fun i => .sum _ fun j =>
    (smooth_multiple _ (hd (hB k) i)).mul (hd hs j)
  have hE (ν : Fin 3) : SmoothScalar x.I (E ν) := (G.smooth ν).mul (hd hs ν)
  have hsum : F = fun p => ∑ a : Fin G.q ⊕ Fin 3, Sum.elim T E a p := by
    refine G.form.trans (funext fun p => ?_)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,T,E,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have h₅ (k : Fin G.q) : x.leaves.bulk (single (T k)) ≤
      ENNReal.ofReal (a * c₂ * c₃) * (x.eta * x.Y) := by
    calc x.leaves.bulk (single (T k))
        ≤ ENNReal.ofReal a * (x.signed h * (ENNReal.ofReal c₂ * x.Z s)) :=
          (signed_term (by omega) (G.entry k) hs (G.skew k) (G.length k)).trans
            (mul_le_mul_right (mul_le_mul_right (ht x s (by omega) ψ hψ).2 _) _)
      _ = ENNReal.ofReal a * ENNReal.ofReal c₂ * (x.signed h * x.Z s) := by ring
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal c₂ * (ENNReal.ofReal c₃ * (x.eta * x.Y)) :=
          mul_le_mul_right (hY x) _
      _ = _ := by
        rw [ENNReal.ofReal_mul hb₀,ENNReal.ofReal_mul ha₀]
        ring
  have h₆ (ν : Fin 3) : x.leaves.bulk (single (E ν)) ≤ ENNReal.ofReal c₄ * (x.eta * x.Y) :=
    he x ψ hψ (G.R ν) (G.smooth ν) (fun h₀ => G.low h₀ ν) (fun h₁ => G.high h₁ ν) ν
  rw [hsum]
  refine (x.bulk_sum (Sum.rec hT hE)).trans ?_
  rw [Fintype.sum_sum_type]
  have hq : (Finset.univ : Finset (Fin G.q)).card ≤ 3 := by simpa using G.count.2
  refine (add_le_add ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h₅ k).trans
    (nsmul_le_nsmul_left zero_le hq)) (Finset.sum_le_card_nsmul _ _ _ fun ν _ => h₆ ν)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    ENNReal.ofReal_add (mul_nonneg zero_le_three hc₀) (by linarith),
    ENNReal.ofReal_mul (p := 3) (q := a * c₂ * c₃) zero_le_three,
    ENNReal.ofReal_mul (p := 3) (q := c₄) zero_le_three,ENNReal.ofReal_ofNat]
  push_cast
  ring

/-- **Lemma** `st:fd178-1:quadratic-Q`. One constant serves all data with the fixed parameters and
all generators in (Q). -/
theorem quadratic_contractions (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, ∀ F ∈ contractions x.C x.B.B m,
      x.leaves.bulk (single F) ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η * x.Y) := by
  have key (s : Fin (m + 1)) := contracted_row.{u₁,u₂,u₃} (κ := κ) (m := m) (s := s.val)
    (h := m - s.val) (by omega)
  choose c h₁ hc using key
  obtain ⟨c₀,hc₀⟩ := Finite.exists_le c
  refine ⟨max 1 c₀,le_max_left _ _,fun x F hF => ?_⟩
  obtain ⟨s,ψ,h⟩ := (Generators.mem_contractions_iff x.C x.B.B).mp hF
  exact (hc ⟨s,Nat.lt_succ_of_le h.order_le⟩ x ψ F h).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal ((hc₀ _).trans (le_max_right _ _))) _)

end Curvature.Recovery.ForcingModel
