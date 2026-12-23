import Curvature.TransportCap.Derived

/-!
# Transport from the full screen square, part (i)

Theorem `st:a17-transport-cap:decomposition`(i). The caps of the three terms converge absolutely
almost everywhere and have second norms at most `C e (𝓡_ν([1]) + (K c_*)^k γ)`. The coefficients
`|χ_ν|`, `d_ν` and `1` have finite `Q_ν` norms, so the third transported product bound gives the
norm `L²_z L¹_t` of the cap of each derivative.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} (c : Cap G) (m : Localizer Ksh) {a : ℤ} {k : ℕ}
    {P μ g F : ℝ × Space → Sphere → ℝ} {B κ C : ℝ} {p : ℝ × Space}

/-- The symbol `-d_ν F₂ + F₃`. -/
def rest (P μ : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  -(G.d p c.ν * c.second m μ p θ) + c.third m P μ p θ

/-- The product with a function of the point preserves absolute convergence. -/
theorem finite_smul {y : ℝ} {F' : ℝ × Space → Sphere → ℝ} (h : c.absolute a k F p < ⊤)
    (he : ∀ θ ∈ c.cap, F' p θ = y * F p θ) : c.absolute a k F' p < ⊤ :=
  (c.absolute_scale (C := |y|) (F' := F) fun θ hθ => by rw [he θ hθ,abs_mul]).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

theorem finite_add {F' F'' : ℝ × Space → Sphere → ℝ} (hF : c.Symbol F) (hp : p.1 ∈ Icc 0 S)
    (h : c.absolute a k F p < ⊤) (h' : c.absolute a k F' p < ⊤)
    (he : ∀ θ ∈ c.cap, F'' p θ = F p θ + F' p θ) : c.absolute a k F'' p < ⊤ :=
  (c.absolute_add hF hp fun θ hθ => by
    rw [he θ hθ]
    exact abs_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h,h'⟩)

namespace Weighted

variable {c m} (w : c.Weighted m B κ P μ)
include w

theorem borel_rest : c.Symbol (c.rest m P μ) :=
  ((Measurable.mul c.symbol_d.centre w.borel_second).neg).add w.borel_third

/-- The expansion of the caps at a point at which the caps of the three terms converge. -/
theorem signed_expansion (hg : ∀ θ, g p θ = G.cutSlope m p θ * P p θ * G.tau p θ -
      m.χ₀ p.2 * P p θ * G.size p (G.chi p θ) ^ 2 - m.χ₀ p.2 * μ p θ * G.d p θ * G.tau p θ)
    (hp : p.1 ∈ Icc 0 S) (h1 : c.absolute a k (c.first m P) p < ⊤)
    (h2 : c.absolute a k (c.second m μ) p < ⊤) (h3 : c.absolute a k (c.third m P μ) p < ⊤) :
    c.absolute a k g p < ⊤ ∧ ∀ e : SliceFrame G.slab,
      c.signed e a k g p = (G.size p (G.chi p c.ν) : ℂ) • c.signed e a k (c.first m P) p +
        c.signed e a k (c.rest m P μ) p ∧
      c.signed e a k (c.rest m P μ) p = ((-G.d p c.ν : ℝ) : ℂ) • c.signed e a k (c.second m μ) p +
        c.signed e a k (c.third m P μ) p := by
  let f₁ (p : ℝ × Space) (θ : Sphere) : ℝ := G.size p (G.chi p c.ν) * c.first m P p θ
  let f₂ (p : ℝ × Space) (θ : Sphere) : ℝ := -(G.d p c.ν * c.second m μ p θ)
  have s₁ : c.Symbol f₁ := Measurable.mul c.symbol_size.centre w.borel_first
  have s₂ : c.Symbol f₂ := (Measurable.mul c.symbol_d.centre w.borel_second).neg
  have a₁ : c.absolute a k f₁ p < ⊤ := c.finite_smul h1 fun _ _ => rfl
  have a₂ : c.absolute a k f₂ p < ⊤ :=
    c.finite_smul (y := -G.d p c.ν) h2 fun _ _ => (neg_mul _ _).symm
  have a₃ : c.absolute a k (c.rest m P μ) p < ⊤ := c.finite_add s₂ hp a₂ h3 fun _ _ => rfl
  have hs (θ : Sphere) : g p θ = f₁ p θ + c.rest m P μ p θ :=
    (hg θ).trans ((c.expansion_eq m p θ).trans (add_assoc _ _ _))
  refine ⟨c.finite_add s₁ hp a₁ a₃ fun θ _ => hs θ,fun e => ⟨?_,?_⟩⟩
  · rw [c.signed_add s₁ w.borel_rest hp a₁ a₃ fun θ _ => hs θ]
    exact congrArg (· + _) (c.signed_mul fun _ _ => rfl)
  · rw [c.signed_add (F'' := c.rest m P μ) s₂ w.borel_third hp a₂ h3 fun _ _ => rfl]
    exact congrArg (· + _) (c.signed_mul fun _ _ => (neg_mul _ _).symm)

/-- The caps of the three terms converge almost everywhere, with common second norms. -/
theorem second_norms (hF : c.FirstOrder m.ε) (hT : c.Test m.ε C) (hB : 1 ≤ B) (hκ : 0 ≤ κ)
    (hC : 1 ≤ C) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) :
    ∀ F ∈ ({c.first m P,c.second m μ,c.third m P μ} : Set (ℝ × Space → Sphere → ℝ)),
      (∀ᵐ p ∂G.V, c.absolute a k F p < ⊤) ∧ ∀ e : SliceFrame G.slab,
        eLpNorm (c.signed e a k F) 2 G.V ≤
          ENNReal.ofReal (4 * B ^ 2 * C * κ * secondConstant K C * m.ε) *
            (c.R (c.signed e a k fun _ _ => 1) + ENNReal.ofReal (c.base k)) := by
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hD : 0 ≤ 4 * B ^ 2 * C * κ := by positivity
  have hv {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) := w.values hB hκ hC hp c.center_mem
  have hi {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap) :=
    w.increments hB hκ hC hp hθ
  rintro F (rfl | rfl | rfl)
  · exact c.term_norm hF hT m.pos.le hε' hC0 ha w.borel_first hD (fun p hp => (hv hp).1)
      fun p hp θ hθ => (hi hp hθ).1
  · exact c.term_norm hF hT m.pos.le hε' hC0 ha w.borel_second hD (fun p hp => (hv hp).2.1)
      fun p hp θ hθ => (hi hp hθ).2.1
  · exact c.term_norm hF hT m.pos.le hε' hC0 ha w.borel_third hD (fun p hp => (hv hp).2.2.1)
      fun p hp θ hθ => (hi hp hθ).2.2

end Weighted

/-- The norm `Q_ν` of the constant `1` is at most one, since `S ≤ 1`. -/
theorem Q_one : c.Q (fun _ => (1:ℝ)) ≤ 1 := by
  change mixed volume (Icc 0 S) ⊤ 2 (fun _ => (1:ℝ)) ≤ 1
  rw [mixed,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun z => ?_)
  rw [enorm_eq_self,eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,enorm_one,one_mul,
    Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  refine ENNReal.rpow_le_one ?_ (by positivity)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal G.height_le

/-- Part (i) of Theorem `st:a17-transport-cap:decomposition`. The constant depends on `K`, `K_sh`,
the constant `C₁` of the scalar test and the powers only. The bound also holds if the ray norm on
its right is infinite. -/
theorem transport_absolute (K Ksh C₁ : ℝ) (hC₁ : 1 ≤ C₁) (V : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : ℝ} (G : Transport S K) (c : Cap G) (m : Localizer Ksh),
      c.FirstOrder m.ε → c.Test m.ε C₁ → ∀ v ∈ V, ∀ r k : ℕ, ∀ a ∈ Icc (-2:ℤ) 1,
        ∀ g ∈ G.derived m v r, (∀ᵐ p ∂G.V, c.absolute a k g p < ⊤) ∧ ∀ e : SliceFrame G.slab,
          c.one (c.signed e a k g) ≤ ENNReal.ofReal (C * (m.ε * (1 / 64) ^ r)) *
            (c.R (c.signed e a k fun _ _ => 1) + ENNReal.ofReal ((K * c.c) ^ k * c.γ)) := by
  obtain ⟨B,hB,hw⟩ := exists_weighted K Ksh V
  refine ⟨max 1 (3 * K * √(4 * K) * (4 * B ^ 2 * C₁ * secondConstant K C₁)),le_max_left _ _,
    fun {S} G c m hF hT v hv r k a ha g hg => ?_⟩
  obtain ⟨P,μ,w,he⟩ := hw G c m hF v hv r g hg
  have hK := G.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hε := m.pos.le
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hκ : (0:ℝ) ≤ (1 / 64) ^ r := by positivity
  have hn := w.second_norms hF hT hB hκ hC₁ ha k
  obtain ⟨f1,n1⟩ := hn (c.first m P) (.inl rfl)
  obtain ⟨f2,n2⟩ := hn (c.second m μ) (.inr (.inl rfl))
  obtain ⟨f3,n3⟩ := hn (c.third m P μ) (.inr (.inr rfl))
  have hx : ∀ᵐ p ∂G.V, c.absolute a k g p < ⊤ ∧ ∀ e : SliceFrame G.slab,
      ‖c.signed e a k g p‖ₑ ≤
        ‖G.size p (G.chi p c.ν)‖ₑ * ‖c.signed e a k (c.first m P) p‖ₑ +
          (‖G.d p c.ν‖ₑ * ‖c.signed e a k (c.second m μ) p‖ₑ +
            ‖(1:ℝ)‖ₑ * ‖c.signed e a k (c.third m P μ) p‖ₑ) := by
    filter_upwards [f1,f2,f3,G.ae_slab] with p h1 h2 h3 hp
    obtain ⟨h4,h5⟩ := w.signed_expansion (he p hp) hp h1 h2 h3
    have hr (y : ℝ) : ‖(y : ℂ)‖ₑ = ‖y‖ₑ := (ofReal_norm _).symm.trans
      ((congrArg ENNReal.ofReal (Complex.norm_real y)).trans (ofReal_norm y))
    refine ⟨h4,fun e => ?_⟩
    obtain ⟨h6,h7⟩ := h5 e
    rw [h6,h7]
    refine (enorm_add_le _ _).trans (add_le_add (le_of_eq ?_)
      ((enorm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))))
    · rw [enorm_smul,hr]
    · rw [enorm_smul,hr,enorm_neg]
    · rw [enorm_one,one_mul]
  refine ⟨hx.mono fun _ h => h.1,fun e => ?_⟩
  set W := c.R (c.signed e a k fun _ _ => 1) + ENNReal.ofReal (c.base k)
  set N := ENNReal.ofReal (4 * B ^ 2 * C₁ * (1 / 64) ^ r * secondConstant K C₁ * m.ε) * W
  have k1 : Measurable (c.slab.restrict fun p => ‖G.size p (G.chi p c.ν)‖ₑ) :=
    (c.symbol_size.at c.center_mem).enorm
  have k2 : Measurable (c.slab.restrict fun p => ‖G.d p c.ν‖ₑ) :=
    (c.symbol_d.at c.center_mem).enorm
  have k3 : Measurable (c.slab.restrict fun _ => ‖(1:ℝ)‖ₑ) := measurable_const
  have z1 : Measurable (c.slab.restrict fun p => ‖c.signed e a k (c.first m P) p‖ₑ) :=
    (c.signed_borel e w.borel_first).enorm
  have z2 : Measurable (c.slab.restrict fun p => ‖c.signed e a k (c.second m μ) p‖ₑ) :=
    (c.signed_borel e w.borel_second).enorm
  have z3 : Measurable (c.slab.restrict fun p => ‖c.signed e a k (c.third m P μ) p‖ₑ) :=
    (c.signed_borel e w.borel_third).enorm
  have m1 : Measurable (c.slab.restrict fun p => ‖G.size p (G.chi p c.ν)‖ₑ *
    ‖c.signed e a k (c.first m P) p‖ₑ) := k1.mul z1
  have m2 : Measurable (c.slab.restrict fun p => ‖G.d p c.ν‖ₑ *
    ‖c.signed e a k (c.second m μ) p‖ₑ) := k2.mul z2
  have m3 : Measurable (c.slab.restrict fun p => ‖(1:ℝ)‖ₑ *
    ‖c.signed e a k (c.third m P μ) p‖ₑ) := k3.mul z3
  have m4 : Measurable (c.slab.restrict fun p => ‖G.d p c.ν‖ₑ *
    ‖c.signed e a k (c.second m μ) p‖ₑ + ‖(1:ℝ)‖ₑ * ‖c.signed e a k (c.third m P μ) p‖ₑ) :=
    m2.add m3
  have q0 : ENNReal.ofReal (K * m.ε) ≤ ENNReal.ofReal K :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK0.le hε')
  have q1 : c.Q (fun p => G.size p (G.chi p c.ν)) ≤ ENNReal.ofReal K :=
    (le_self_add.trans hF.centre).trans q0
  have q2 : c.Q (fun p => G.d p c.ν) ≤ ENNReal.ofReal K := (le_add_self.trans hF.centre).trans q0
  have q3 : c.Q (fun _ => (1:ℝ)) ≤ ENNReal.ofReal K := c.Q_one.trans (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hK)
  have p1 := (G.products c.ν k1 z1).2.2
  have p2 := (G.products c.ν k2 z2).2.2
  have p3 := (G.products c.ν (M := fun _ => (1:ℝ)) k3 z3).2.2
  have hs {Q Z : ℝ≥0∞} (hQ : Q ≤ ENNReal.ofReal K) (hZ : Z ≤ N) :
      ENNReal.ofReal √(4 * K) * (Q * Z) ≤ ENNReal.ofReal √(4 * K) * (ENNReal.ofReal K * N) :=
    mul_le_mul_right (mul_le_mul' hQ hZ) _
  have h1 : c.one (c.signed e a k g) ≤ 3 * (ENNReal.ofReal √(4 * K) * (ENNReal.ofReal K * N)) := by
    refine ((G.chart c.ν).one_ae ((G.ae_ray c.ν hx).mono fun z hz => hz.mono fun t ht => ?_)).trans
      (((G.chart c.ν).one_add m1 m4).trans ((add_le_add (p1.trans (hs q1 (n1 e)))
        (((G.chart c.ν).one_add m2 m3).trans (add_le_add (p2.trans (hs q2 (n2 e)))
          (p3.trans (hs q3 (n3 e)))))).trans_eq ?_))
    · rw [enorm_eq_self]
      exact ht.2 e
    · ring
  refine h1.trans ?_
  have h3 : (3:ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
  have hsc : 0 ≤ secondConstant K C₁ := by
    unfold secondConstant
    positivity
  rw [h3]
  calc ENNReal.ofReal 3 * (ENNReal.ofReal √(4 * K) * (ENNReal.ofReal K * N)) =
        ENNReal.ofReal (3 * K * √(4 * K) * (4 * B ^ 2 * C₁ * secondConstant K C₁) *
          (m.ε * (1 / 64) ^ r)) * W := by
        simp only [N]
        rw [← mul_assoc (ENNReal.ofReal K),← mul_assoc (ENNReal.ofReal √(4 * K)),
          ← mul_assoc (ENNReal.ofReal 3),← ENNReal.ofReal_mul hK0.le,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity))) _

end Cap

end Curvature.TransportCap
