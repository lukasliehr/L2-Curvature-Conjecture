import Curvature.Aggregation.CapTransfer.FrozenCap
import Curvature.Aggregation.CapTransfer.OppositeNorms

/-!
# The products of two opposite caps on a transport slab

The abstract form of Lemma `st:fd139-1:test-transport`. Two caps of one transport slab have the same
frequency, aperture, cutoff and split, and `r = √Λ θ ≥ 1`. The first one carries `G_ϖ = Lf + ϖ d f`
or `f`. On the second one a scalar symbol `T` is bounded by a Borel majorant `B` with own second
norm at most `N`, in the form `(1+|χ|)|T| ≤ B` or `|T| ≤ (1+|χ|)B`. The product of the length of the
first cap and the absolute second cap is bounded in `L¹(dV)` by `N √Λ (1+θΛ^t)` with `t = 5/12` and
`t = 1/3`, times both weights.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs (rank_mono rank_nonneg)
open Optical.AngularGeometry Optical.PhaseSlab
open TransportCap (Cap Localizer SliceFrame Transport rank)

variable {S K Ksh : ℝ}

/-- The data of two opposite caps in one order. The centre comparison is the `L⁶(dV)` bound of the
increment of `Y` between the two centres. -/
structure OppositeCaps {G : Transport S K} (c c' : Cap G) (m : Localizer Ksh)
    (X Y : ℝ × Space → Sphere → Tensor Space 0 2) (A₀ C₀ K₁ gap : ℝ) : Prop where
  first : c.Physical m X Y A₀ C₀
  second : c'.Physical m X Y A₀ C₀
  frequency : c'.Λ = c.Λ
  aperture : c'.c = c.c
  centres : eLpNorm (fun p => G.size p (Y p c.ν - Y p c'.ν,0)) 6 G.V ≤
    ENNReal.ofReal (K₁ * m.ε * gap)
  separated : 1 ≤ √c.Λ * gap

variable {G : Transport S K} {c c' : Cap G} {m : Localizer Ksh}
    {X Y : ℝ × Space → Sphere → Tensor Space 0 2} {A₀ C₀ K₁ gap : ℝ}

namespace OppositeCaps

/-- The hypotheses are symmetric in the two caps. -/
theorem swap (h : OppositeCaps c c' m X Y A₀ C₀ K₁ gap) :
    OppositeCaps c' c m X Y A₀ C₀ K₁ gap where
  first := h.second
  second := h.first
  frequency := h.frequency.symm
  aperture := h.aperture.symm
  centres := (eLpNorm_congr_ae (.of_forall fun p => shearGap_comm (G := G) (Y := Y) (p := p)
    (θ := c.ν) c'.ν)).trans_le h.centres
  separated := h.frequency ▸ h.separated

variable (h : OppositeCaps c c' m X Y A₀ C₀ K₁ gap)
include h

theorem gap_pos : 0 < gap := by
  by_contra hg
  have h1 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg c.Λ) (not_lt.mp hg)
  linarith [h.separated]

/-- The radius of the caps is at most the distance of the centres. -/
theorem radius_le : c'.δ ≤ gap := by
  have h1 : 0 < √c.Λ := Real.sqrt_pos.mpr c.Λ_pos
  have h2 : c'.δ = c.c / √c.Λ := by
    change c'.c / √c'.Λ = _
    rw [h.frequency,h.aperture]
  rw [h2,div_le_iff₀ h1,mul_comm]
  exact c.le_one.trans h.separated

/-- `‖M_ω‖_{L⁶(dV)} ≤ (K₁+K_sh)ηθ`. -/
theorem gap_norm (hK₁ : 0 ≤ K₁) {θ : Sphere} (hθ : θ ∈ c'.cap) :
    eLpNorm (fun p => shearGap G Y c.ν p θ) 6 G.V ≤ ENNReal.ofReal ((K₁ + Ksh) * gap) := by
  have hg := h.gap_pos.le
  have hs : 0 ≤ Ksh := zero_le_one.trans m.one_le
  have hε := m.pos.le
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  refine (shearGap_norm h.first.split h.second.split hε hs (by positivity) h.centres hθ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc K₁ * m.ε * gap + Ksh * m.ε * c'.δ ≤ K₁ * m.ε * gap + Ksh * m.ε * gap :=
        add_le_add_right (mul_le_mul_of_nonneg_left h.radius_le (by positivity)) _
    _ = m.ε * ((K₁ + Ksh) * gap) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hε'

end OppositeCaps

/-- The constant of the second cap. -/
def oppositeConstant (K Ksh K₁ : ℝ) : ℝ := rowConstant K Ksh * (64 * (1 + (K₁ + Ksh)))

theorem oppositeConstant_ge (hK : 1 ≤ K) (hs : 1 ≤ Ksh) (hK₁ : 0 ≤ K₁) :
    1 ≤ oppositeConstant K Ksh K₁ := by
  have h1 := rowConstant_ge (zero_le_one.trans hK) (zero_le_one.trans hs)
  exact one_le_mul_of_one_le_of_one_le h1 (by linarith)

variable {t B : ℝ × Space → Sphere → ℝ} {A N u v : ℝ}

/-- The combination of the two halves. The functions `f`, `g` are the factors of the first cap in
`L²` and `L³`, with the bounds `u` and `u v`. -/
theorem opposite_estimate (h : OppositeCaps c c' m X Y A₀ C₀ K₁ gap) (hK₁ : 0 ≤ K₁) (hA : K ≤ A)
    (k : ℕ) (hB : c'.Symbol B) (hN : 0 ≤ N) (hown : c'.own 2 B ≤ ENNReal.ofReal N)
    (hu : 0 ≤ u) (hv : 0 ≤ v) {U f g : ℝ × Space → ℝ≥0∞} (hf : AEMeasurable f G.V)
    (hg : AEMeasurable g G.V) (nf : eLpNorm f 2 G.V ≤ ENNReal.ofReal u)
    (ng : eLpNorm g 3 G.V ≤ ENNReal.ofReal (u * v))
    (hU : ∀ᵐ p ∂G.V, U p * c'.absolute (-1) k t p ≤ ENNReal.ofReal (rowConstant K Ksh) *
      (f p * c'.absolute (-1) k B p + g p * c'.absolute (-1) k (gapSymbol G Y c.ν B) p)) :
    ∫⁻ p, U p * c'.absolute (-1) k t p ∂G.V ≤ ENNReal.ofReal (oppositeConstant K Ksh K₁ *
      (u * capSize c' A N k * (√c.Λ * (1 + gap * v)))) := by
  have ha : (-1:ℤ) ∈ Icc (-2:ℤ) 1 := ⟨by norm_num,by norm_num⟩
  have hK0 : 0 ≤ K := zero_le_one.trans G.one_le
  have hs : 0 ≤ Ksh := zero_le_one.trans m.one_le
  have hgap := h.gap_pos.le
  have hM := shearGap_symbol h.first.split h.second.split
  have hQ : c'.Symbol (gapSymbol G Y c.ν B) := Measurable.mul hM hB
  have hb := mul_nonneg (c'.base_nonneg k) (Real.sqrt_nonneg c'.Λ)
  have n1 := second_real c' hB ha k hown
  have n2 := mixed_real c' hB hM ha k hown fun θ hθ => h.gap_norm hK₁ hθ
  have hD : 0 ≤ rowConstant K Ksh := zero_le_one.trans (rowConstant_ge hK0 hs)
  refine (opposite_holder hf hg (G.ae_borel (c'.absolute_borel hB))
    (G.ae_borel (c'.absolute_borel hQ)) hU ENNReal.ofReal_ne_top nf n1 ng n2).trans ?_
  have hE : c'.base k * √c'.Λ * N ≤ capSize c' A N k * √c.Λ := by
    have h1 := rank_le_capSize c' hK0 hA zero_le_one hN k
    rw [one_mul] at h1
    have h2 : c'.base k * N ≤ capSize c' A N k := by
      refine le_trans ?_ h1
      rw [Cap.base]
      calc (K * c'.c) ^ k * c'.γ * N = (K * c'.c) ^ k * (N * c'.γ) := by ring
        _ ≤ rank K 1 c'.c k * (N * c'.γ) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hN c'.γ_nonneg)
            rw [rank,one_mul]
            exact le_mul_of_one_le_right (pow_nonneg (mul_nonneg hK0 c'.pos.le) k)
              (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg k)))
        _ = _ := by ring
    rw [h.frequency]
    calc c'.base k * √c.Λ * N = c'.base k * N * √c.Λ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hE0 : 0 ≤ c'.base k * √c'.Λ * N := mul_nonneg hb hN
  have hL : 0 ≤ (K₁ + Ksh) * gap := mul_nonneg (add_nonneg hK₁ hs) hgap
  have e1 : ENNReal.ofReal u * (ENNReal.ofReal (64 * (c'.base k * √c'.Λ)) * ENNReal.ofReal N) =
      ENNReal.ofReal (u * (64 * (c'.base k * √c'.Λ) * N)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hb),← ENNReal.ofReal_mul hu]
  have e2 : ENNReal.ofReal (u * v) * (ENNReal.ofReal (64 * (c'.base k * √c'.Λ)) *
      (ENNReal.ofReal N * ENNReal.ofReal ((K₁ + Ksh) * gap))) =
        ENNReal.ofReal (u * v * (64 * (c'.base k * √c'.Λ) * (N * ((K₁ + Ksh) * gap)))) := by
    rw [← ENNReal.ofReal_mul hN,← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hb),
      ← ENNReal.ofReal_mul (mul_nonneg hu hv)]
  rw [e1,e2,← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hD]
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 : 1 + v * ((K₁ + Ksh) * gap) ≤ (1 + (K₁ + Ksh)) * (1 + gap * v) := by
    have h1 : 0 ≤ gap * v := mul_nonneg hgap hv
    have h2 : 0 ≤ K₁ + Ksh := add_nonneg hK₁ hs
    have h3 : (1 + (K₁ + Ksh)) * (1 + gap * v) =
        1 + v * ((K₁ + Ksh) * gap) + (K₁ + Ksh + gap * v) := by ring
    rw [h3]
    exact le_add_of_nonneg_right (add_nonneg h2 h1)
  have i2 : 0 ≤ 1 + v * ((K₁ + Ksh) * gap) := add_nonneg zero_le_one (mul_nonneg hv hL)
  have i3 : 0 ≤ rowConstant K Ksh * 64 * u := mul_nonneg (mul_nonneg hD (by norm_num)) hu
  calc rowConstant K Ksh * (u * (64 * (c'.base k * √c'.Λ) * N) +
        u * v * (64 * (c'.base k * √c'.Λ) * (N * ((K₁ + Ksh) * gap)))) =
        rowConstant K Ksh * 64 * u * (c'.base k * √c'.Λ * N * (1 + v * ((K₁ + Ksh) * gap))) := by
        ring
    _ ≤ rowConstant K Ksh * 64 * u * (capSize c' A N k * √c.Λ *
          ((1 + (K₁ + Ksh)) * (1 + gap * v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hE i1 i2 (hE0.trans hE)) i3
    _ = _ := by
        rw [oppositeConstant]
        ring

/-- The absolute caps of the majorant and of its product with `M_ω` are finite almost
everywhere. -/
theorem opposite_finite (h : OppositeCaps c c' m X Y A₀ C₀ K₁ gap) (hK₁ : 0 ≤ K₁) (k : ℕ)
    (hB : c'.Symbol B) (hown : c'.own 2 B ≤ ENNReal.ofReal N) :
    ∀ᵐ p ∂G.V, c'.absolute (-1) k B p < ⊤ ∧
      c'.absolute (-1) k (gapSymbol G Y c.ν B) p < ⊤ := by
  have ha : (-1:ℤ) ∈ Icc (-2:ℤ) 1 := ⟨by norm_num,by norm_num⟩
  have hM := shearGap_symbol h.first.split h.second.split
  have hQ : c'.Symbol (gapSymbol G Y c.ν B) := Measurable.mul hM hB
  have h32 : (3 / 2 : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
  have n1 := second_real c' hB ha k hown
  have n2 := mixed_real c' hB hM ha k hown fun θ hθ => h.gap_norm hK₁ hθ
  filter_upwards [c'.converges hB two_ne_zero (n1.trans_lt (by finiteness)).ne,
    c'.converges hQ h32 (n2.trans_lt (by finiteness)).ne] with p h1 h2
  exact ⟨h1,h2⟩

private theorem complex_enorm (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ :=
  (ofReal_norm _).symm.trans ((congrArg ENNReal.ofReal (Complex.norm_real x)).trans (ofReal_norm x))

private theorem length_norm {W : Type*} [NormedAddCommGroup W] {H : ℝ × Space → W} {q : ℝ≥0∞} :
    eLpNorm (fun p => ‖H p‖ₑ) q G.V = eLpNorm H q G.V :=
  eLpNorm_congr_enorm_ae (.of_forall fun _ => enorm_eq_self _)

/-- **The rows with `g = G_ϖ`.** The symbol `T` on the second cap satisfies `(1+|χ|)|T| ≤ B`. This
covers `d_Pf` and `Zf`. The constant depends only on the constants of the records and on `K₁`. -/
theorem opposite_derivative (K Ksh A₀ C₀ K₁ : ℝ) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) (hK : 1 ≤ K)
    (hs : 1 ≤ Ksh) (hK₁ : 0 ≤ K₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : ℝ} {G : Transport S K} {c c' : Cap G} {m : Localizer Ksh}
      {X Y : ℝ × Space → Sphere → Tensor Space 0 2} {gap : ℝ},
      OppositeCaps c c' m X Y A₀ C₀ K₁ gap → ∀ A : ℝ, K ≤ A → A₀ ≤ A → ∀ r k k' : ℕ,
      ∀ w ∈ ({0,1} : Set ℝ), ∀ e : SliceFrame G.slab, ∀ {t B : ℝ × Space → Sphere → ℝ} {N : ℝ},
      c'.Symbol B → 0 ≤ N → c'.own 2 B ≤ ENNReal.ofReal N →
      (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c'.cap,
        (1 + G.size p (G.chi p θ)) * |t p θ| ≤ B p θ) →
      (∀ᵐ p ∂G.V, c'.absolute (-1) k' t p < ⊤) ∧
      ∫⁻ p, ‖c.signed e (-1) k (derivedSymbol G m r w) p‖ₑ * c'.absolute (-1) k' t p ∂G.V ≤
        ENNReal.ofReal (C * (capSize c A (m.ε * (1 / 64) ^ r) k * capSize c' A N k' *
          (√c.Λ * (1 + gap * c.Λ ^ (5 / 12 : ℝ))))) := by
  obtain ⟨C,hC,H⟩ := frozen_derivative K Ksh A₀ C₀ hA₀ hC₀
  have hO := oppositeConstant_ge hK hs hK₁
  refine ⟨oppositeConstant K Ksh K₁ * C,one_le_mul_of_one_le_of_one_le hO hC,?_⟩
  intro S G c c' m X Y gap h A hKA hA r k k' w hw e t B N hB hN hown ht
  obtain ⟨R,V,mR,mV,-,h1,h2,h3,-⟩ := H G c m X Y h.first A hKA hA r k w hw e
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hs0 : 0 ≤ Ksh := zero_le_one.trans hs
  have hD : (1:ℝ≥0∞) ≤ ENNReal.ofReal (rowConstant K Ksh) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (rowConstant_ge (zero_le_one.trans hK) hs0)
  have hrow (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) := weighted_row (a := -1) (k := k')
    h.first.split h.first.first h.second.split h.second.first hε' hs0 hB hp (ht p hp)
  constructor
  · filter_upwards [opposite_finite h hK₁ k' hB hown,G.ae_slab] with p h4 hp
    exact (hrow p hp).1.trans_lt h4.1
  have hu : 0 ≤ C * capSize c A (m.ε * (1 / 64) ^ r) k := mul_nonneg (zero_le_one.trans hC)
    (capSize_nonneg c (zero_le_one.trans (hA₀.trans hA)) (mul_nonneg m.pos.le (by positivity)) k)
  refine (opposite_estimate h hK₁ hKA k' hB hN hown hu (Real.rpow_nonneg c.Λ_pos.le _)
    (f := fun p => ‖R p‖ₑ + ‖V p‖ₑ) (g := fun p => ‖R p‖ₑ) (mR.enorm.add mV.enorm) mR.enorm
      ?_ (length_norm.trans_le h3) ?_).trans_eq ?_
  · exact (eLpNorm_add_le mR.enorm.aestronglyMeasurable mV.enorm.aestronglyMeasurable
      one_le_two).trans ((add_le_add length_norm.le length_norm.le).trans h2)
  · filter_upwards [h1,G.ae_slab] with p h4 hp
    obtain ⟨h5,h6⟩ := hrow p hp
    have h7 : ‖c.signed e (-1) k (derivedSymbol G m r w) p‖ₑ ≤
        ‖G.size p (G.chi p c.ν)‖ₑ * ‖R p‖ₑ + ‖V p‖ₑ := by
      rw [h4,← complex_enorm,← enorm_smul]
      exact enorm_add_le _ _
    set T := c'.absolute (-1) k' t p
    set P := c'.absolute (-1) k' B p
    set Q := c'.absolute (-1) k' (gapSymbol G Y c.ν B) p
    set D := ENNReal.ofReal (rowConstant K Ksh)
    calc _ ≤ (‖G.size p (G.chi p c.ν)‖ₑ * ‖R p‖ₑ + ‖V p‖ₑ) * T := mul_le_mul_left h7 _
      _ = ‖R p‖ₑ * (‖G.size p (G.chi p c.ν)‖ₑ * T) + ‖V p‖ₑ * T := by ring
      _ ≤ ‖R p‖ₑ * (D * (P + Q)) + ‖V p‖ₑ * (D * P) := add_le_add (mul_le_mul_right h6 _)
          (mul_le_mul_right (h5.trans (le_mul_of_one_le_left' hD)) _)
      _ = _ := by ring
  · congr 1
    ring

/-- **The row with `g = f`.** The symbol `T` on the second cap satisfies `|T| ≤ (1+|χ|)B`. This
covers `d_P(Lf)`. -/
theorem opposite_plain (K Ksh A₀ C₀ K₁ : ℝ) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) (hK : 1 ≤ K)
    (hs : 1 ≤ Ksh) (hK₁ : 0 ≤ K₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : ℝ} {G : Transport S K} {c c' : Cap G} {m : Localizer Ksh}
      {X Y : ℝ × Space → Sphere → Tensor Space 0 2} {gap : ℝ},
      OppositeCaps c c' m X Y A₀ C₀ K₁ gap → ∀ A : ℝ, K ≤ A → A₀ ≤ A → ∀ r k k' : ℕ,
      ∀ e : SliceFrame G.slab, ∀ {t B : ℝ × Space → Sphere → ℝ} {N : ℝ},
      c'.Symbol B → 0 ≤ N → c'.own 2 B ≤ ENNReal.ofReal N →
      (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c'.cap, 0 ≤ B p θ ∧
        |t p θ| ≤ (1 + G.size p (G.chi p θ)) * B p θ) →
      (∀ᵐ p ∂G.V, c'.absolute (-1) k' t p < ⊤) ∧
      ∫⁻ p, ‖c.signed e (-1) k (G.symbol m r) p‖ₑ * c'.absolute (-1) k' t p ∂G.V ≤
        ENNReal.ofReal (C * (capSize c A (m.ε * (1 / 64) ^ r) k * capSize c' A N k' *
          (√c.Λ * (1 + gap * c.Λ ^ (1 / 3 : ℝ))))) := by
  have hO := oppositeConstant_ge hK hs hK₁
  have hP : 1 ≤ plainConstant K C₀ := by
    have h1 : 0 ≤ √(2 * K) * K * C₀ := by positivity
    rw [plainConstant]
    linarith
  refine ⟨oppositeConstant K Ksh K₁ * plainConstant K C₀,
    one_le_mul_of_one_le_of_one_le hO hP,?_⟩
  intro S G c c' m X Y gap h A hKA hA r k k' e t B N hB hN hown ht
  obtain ⟨mH,-,h2,-,h3⟩ := frozen_plain h.first hKA hA r k e
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hs0 : 0 ≤ Ksh := zero_le_one.trans hs
  have hrow (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) := derivative_row (a := -1) (k := k')
    h.first.split h.first.first h.second.split h.second.first hε' hs0 hB hp
      (fun θ hθ => (ht p hp θ hθ).1) fun θ hθ => (ht p hp θ hθ).2
  constructor
  · filter_upwards [opposite_finite h hK₁ k' hB hown,G.ae_slab] with p h4 hp
    refine (hrow p hp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ?_ h4.1,h4.2⟩))
    finiteness
  have hu : 0 ≤ plainConstant K C₀ * capSize c A (m.ε * (1 / 64) ^ r) k :=
    mul_nonneg (zero_le_one.trans hP) (capSize_nonneg c (zero_le_one.trans (hA₀.trans hA))
      (mul_nonneg m.pos.le (by positivity)) k)
  have mB : AEMeasurable (fun p => ‖G.size p (G.chi p c.ν)‖ₑ) G.V :=
    G.ae_borel (c.symbol_size.at c.center_mem).enorm
  refine (opposite_estimate h hK₁ hKA k' hB hN hown hu (Real.rpow_nonneg c.Λ_pos.le _)
    (f := fun p => ‖c.signed e (-1) k (G.symbol m r) p‖ₑ +
      ‖G.size p (G.chi p c.ν)‖ₑ * ‖c.signed e (-1) k (G.symbol m r) p‖ₑ)
    (g := fun p => ‖c.signed e (-1) k (G.symbol m r) p‖ₑ) (mH.enorm.add (mB.mul mH.enorm))
      mH.enorm ?_ (length_norm.trans_le h3) ?_).trans_eq ?_
  · exact (eLpNorm_add_le mH.enorm.aestronglyMeasurable (mB.mul mH.enorm).aestronglyMeasurable
      one_le_two).trans ((add_le_add_left length_norm.le _).trans h2)
  · filter_upwards [G.ae_slab] with p hp
    refine (mul_le_mul_right (hrow p hp) _).trans_eq ?_
    ring
  · congr 1
    ring

end Curvature.Aggregation.CapTransfer
