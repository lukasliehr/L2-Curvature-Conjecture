import Curvature.Aggregation.CapInputs.SingleCap
import Curvature.Aggregation.CapTransfer.OppositeSplit

/-!
# The cap at the frozen centre

Step 3 of Lemma `st:fd139-1:test-transport`. The transport decomposition with the power list `{0}`
at the radial exponent `-1` writes the cap of `G_ϖ = Lf + ϖ d f` as `B₀ R + V` with `R`, `V` of the
common size `u` in `L²`, and `R` of size `u Λ^{5/12}` in `L³` by interpolation. The cap `H` of the
undifferentiated symbol has size `u` in `L²`, also after multiplication by `B₀`, size `u Λ` in `L^∞`
and hence size `u Λ^{1/3}` in `L³`. Here `u = (A c_*)^k (1+k)^4 e γ` for any `A` above the bases.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs (rank_mono rank_nonneg)
open Optical.AngularGeometry Optical.PhaseSlab
open TransportCap (Cap Localizer SliceFrame Transport half_powers rank third_norm)

section Norms

variable {Z W : Type*} [MeasurableSpace Z] [NormedAddCommGroup W] {μ : Measure Z} {f : Z → W}

/-- Interpolation of the third norm between the second norm and the supremum. -/
theorem third_sup (hf : AEMeasurable (fun x => ‖f x‖) μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (2 / 3 : ℝ) * eLpNorm f ⊤ μ ^ (1 / 3 : ℝ) := by
  have h (q : ℝ≥0∞) : eLpNorm (hf.mk _) q μ = eLpNorm f q μ :=
    (eLpNorm_congr_ae hf.ae_eq_mk.symm).trans (eLpNorm_norm f)
  have he : ENNReal.ofReal (1 - 1 / 3) / 2 + ENNReal.ofReal (1 / 3) / ⊤ = (3:ℝ≥0∞)⁻¹ := by
    have h1 : ENNReal.ofReal (1 - 1 / 3) / 2 ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp)
    rw [ENNReal.div_top,add_zero]
    refine (ENNReal.toReal_eq_toReal_iff' h1 (by finiteness)).mp ?_
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h1 := Sequence.interpolation (μ := μ) (f := hf.mk _) hf.measurable_mk.norm (θ := 1 / 3)
    ⟨by norm_num,by norm_num⟩ he
  rwa [h,h,h,show (1:ℝ) - 1 / 3 = 2 / 3 by norm_num] at h1

/-- The interpolated bound for a product `x (x l)`. -/
theorem third_powers {x l : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) :
    ENNReal.ofReal x ^ (2 / 3 : ℝ) * ENNReal.ofReal (x * l) ^ (1 / 3 : ℝ) =
      ENNReal.ofReal (x * l ^ (1 / 3 : ℝ)) := by
  have h1 : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
    rcases hx.eq_or_lt with rfl | h
    · rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by norm_num),mul_zero]
    · rw [← Real.rpow_add h,show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,Real.rpow_one]
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hx hl) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _),Real.mul_rpow hx hl,← mul_assoc,h1]

end Norms

variable {S K Ksh : ℝ}

/-- The symbol `G_ϖ = Lf + ϖ d f` of a cut trace symbol `f = χ₀ τ (b-1)^r`. -/
def derivedSymbol (G : Transport S K) (m : Localizer Ksh) (r : ℕ) (w : ℝ) (p : ℝ × Space)
    (θ : Sphere) : ℝ :=
  G.along (fun q => G.symbol m r q θ) p θ + w * (G.d p θ * G.symbol m r p θ)

theorem derivedSymbol_mem (G : Transport S K) (m : Localizer Ksh) (r : ℕ) {w : ℝ}
    (hw : w ∈ ({0,1} : Set ℝ)) : derivedSymbol G m r w ∈ G.derived m 0 r := by
  rcases hw with rfl | rfl
  · refine .inr (.inl ?_)
    funext p θ
    rw [Real.rpow_zero,one_mul,derivedSymbol,zero_mul,add_zero]
  · refine .inr (.inr ?_)
    funext p θ
    rw [Real.rpow_zero,one_mul,derivedSymbol,one_mul]

/-- The common size `u = D_k e γ` with `D_k = (A c_*)^k (1+k)^4`. -/
def capSize {G : Transport S K} (c : Cap G) (A e : ℝ) (k : ℕ) : ℝ := rank A 1 c.c k * e * c.γ

theorem capSize_nonneg {G : Transport S K} (c : Cap G) {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (k : ℕ) : 0 ≤ capSize c A e k :=
  mul_nonneg (mul_nonneg (rank_nonneg hA zero_le_one c.pos.le k) he) c.γ_nonneg

/-- The weights of the records in terms of the common size. -/
theorem rank_le_capSize {G : Transport S K} (c : Cap G) {A A' C e : ℝ} (hA' : 0 ≤ A')
    (hA : A' ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e) (k : ℕ) :
    rank A' C c.c k * e * c.γ ≤ C * capSize c A e k := by
  have h1 : rank A' C c.c k = C * rank A' 1 c.c k := by
    rw [rank,rank]
    ring
  have h2 := rank_mono hA' hA zero_le_one le_rfl c.pos.le (C := 1) (C' := 1) k
  rw [h1,capSize]
  calc C * rank A' 1 c.c k * e * c.γ = C * (rank A' 1 c.c k * (e * c.γ)) := by ring
    _ ≤ C * (rank A 1 c.c k * (e * c.γ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (mul_nonneg he c.γ_nonneg)) hC
    _ = _ := by ring

/-- **The cap of `G_ϖ` at the frozen centre.** The constant depends only on the constants of the
transport record. The functions `R`, `V` serve the given exponents and frame. -/
theorem frozen_derivative (K Ksh A₀ C₀ : ℝ) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : ℝ} (G : Transport S K) (c : Cap G) (m : Localizer Ksh)
      (X Y : ℝ × Space → Sphere → Tensor Space 0 2), c.Physical m X Y A₀ C₀ →
      ∀ A : ℝ, K ≤ A → A₀ ≤ A → ∀ r k : ℕ, ∀ w ∈ ({0,1} : Set ℝ), ∀ e : SliceFrame G.slab,
      let u := capSize c A (m.ε * (1 / 64) ^ r) k
      ∃ R V : ℝ × Space → PiLp 2 fun _ : Fin k → Fin 3 => ℂ,
        AEMeasurable R G.V ∧ AEMeasurable V G.V ∧
        (∀ᵐ p ∂G.V, c.absolute (-1) k (derivedSymbol G m r w) p < ⊤) ∧
        (∀ᵐ p ∂G.V, c.signed e (-1) k (derivedSymbol G m r w) p =
          (G.size p (G.chi p c.ν) : ℂ) • R p + V p) ∧
        eLpNorm R 2 G.V + eLpNorm V 2 G.V ≤ ENNReal.ofReal (C * u) ∧
        eLpNorm R 3 G.V ≤ ENNReal.ofReal (C * u * c.Λ ^ (5 / 12 : ℝ)) ∧
        eLpNorm (c.signed e (-1) k (derivedSymbol G m r w)) 2 G.V ≤
          ENNReal.ofReal (C * u * c.Λ ^ (5 / 12 : ℝ)) := by
  obtain ⟨C,hC,H⟩ := Cap.transport_split K Ksh A₀ C₀ hA₀ hC₀ {0}
  refine ⟨C,hC,fun {S} G c m X Y h A hK hA r k w hw e => ?_⟩
  have ha : (-1:ℤ) ∈ Icc (-2:ℤ) 1 := ⟨by norm_num,by norm_num⟩
  obtain ⟨F₁,F₂,s1,s2,h1,h2⟩ := H G c m X Y h.first h.split 0 (Finset.mem_singleton_self _) r k
    (-1) ha e (h.rays.bare e (-1) ha k) (h.rays.trace e (-1) ha k) _ (derivedSymbol_mem G m r hw)
  obtain ⟨⟨b1,b2⟩,h3,h4,h5,h6⟩ := h2 e
  have he : 0 ≤ m.ε * (1 / 64) ^ r := mul_nonneg m.pos.le (by positivity)
  have hl := Real.rpow_nonneg c.Λ_pos.le (5 / 6 : ℝ)
  have hl' := Real.rpow_nonneg c.Λ_pos.le (5 / 12 : ℝ)
  have hu : rank (max K A₀) C c.c k * (m.ε * (1 / 64) ^ r) * c.γ ≤
      C * capSize c A (m.ε * (1 / 64) ^ r) k :=
    rank_le_capSize c (zero_le_one.trans (hA₀.trans (le_max_right _ _))) (max_le hK hA)
      (zero_le_one.trans hC) he k
  have hu0 : 0 ≤ C * capSize c A (m.ε * (1 / 64) ^ r) k := mul_nonneg (zero_le_one.trans hC)
    (capSize_nonneg c (zero_le_one.trans (hA₀.trans hA)) he k)
  have n2 := h4.trans (ENNReal.ofReal_le_ofReal hu)
  have n6 : eLpNorm (c.signed e (-1) k F₁) 6 G.V ≤ ENNReal.ofReal
      (C * capSize c A (m.ε * (1 / 64) ^ r) k * c.Λ ^ (5 / 6 : ℝ)) := by
    refine h5.trans (ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_right hu hl)))
    ring
  have m1 : AEMeasurable (c.signed e (-1) k F₁) G.V := G.ae_borel b1
  refine ⟨c.signed e (-1) k F₁,c.signed e (-1) k F₂,m1,G.ae_borel b2,h1,h3,n2,?_,?_⟩
  · exact (third_norm m1.norm).trans ((mul_le_mul' (ENNReal.rpow_le_rpow
      (le_self_add.trans n2) (by norm_num)) (ENNReal.rpow_le_rpow n6 (by norm_num))).trans_eq
        (half_powers hu0 c.Λ_pos))
  · refine h6.trans (ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_right hu hl')))
    ring

/-- The constant of the cap of the undifferentiated symbol. -/
def plainConstant (K C₀ : ℝ) : ℝ := C₀ + 64 * K + √(2 * K) * K * C₀

variable {G : Transport S K} {c : Cap G} {m : Localizer Ksh}
    {X Y : ℝ × Space → Sphere → Tensor Space 0 2} {A₀ C₀ A : ℝ}

/-- The symbol `f` has size `Ke` on the cap, and it is Borel. -/
theorem plain_symbol (h : c.Physical m X Y A₀ C₀) (r : ℕ) : c.Symbol (G.symbol m r) ∧
    ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
      |G.symbol m r p θ| ≤ K * (m.ε * (1 / 64) ^ r) := by
  refine ⟨((c.symbol_cut m).mul c.symbol_tau).mul ((Measurable.sub_const c.symbol_b 1).pow_const r),
    fun p hp θ hθ => ?_⟩
  have h1 : |m.χ₀ p.2| ≤ 1 := by
    rw [abs_of_nonneg (m.range p.2).1]
    exact (m.range p.2).2
  have h2 := h.first.trace p hp θ hθ
  have h3 : |(G.b p θ - 1) ^ r| ≤ (1 / 64) ^ r := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((h.first.near p hp θ).trans (by norm_num)) r
  rw [Transport.symbol,abs_mul,abs_mul]
  calc |m.χ₀ p.2| * |G.tau p θ| * |(G.b p θ - 1) ^ r| ≤ 1 * (K * m.ε) * (1 / 64) ^ r :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _)
          (mul_nonneg zero_le_one ((abs_nonneg _).trans h2))
    _ = _ := by ring

/-- **The cap of `f`.** The bounds in `L²`, after multiplication by `B₀` in `L²`, in `L^∞` and in
`L³`. -/
theorem frozen_plain (h : c.Physical m X Y A₀ C₀) (hK : K ≤ A) (hA : A₀ ≤ A) (r k : ℕ)
    (e : SliceFrame G.slab) :
    let u := capSize c A (m.ε * (1 / 64) ^ r) k
    let H := c.signed e (-1) k (G.symbol m r)
    AEMeasurable H G.V ∧ (∀ᵐ p ∂G.V, c.absolute (-1) k (G.symbol m r) p < ⊤) ∧
    eLpNorm H 2 G.V + eLpNorm (fun p => ‖G.size p (G.chi p c.ν)‖ₑ * ‖H p‖ₑ) 2 G.V ≤
      ENNReal.ofReal (plainConstant K C₀ * u) ∧
    eLpNorm H ⊤ G.V ≤ ENNReal.ofReal (plainConstant K C₀ * u * c.Λ) ∧
    eLpNorm H 3 G.V ≤ ENNReal.ofReal (plainConstant K C₀ * u * c.Λ ^ (1 / 3 : ℝ)) := by
  intro u H
  have ha : (-1:ℤ) ∈ Icc (-2:ℤ) 1 := ⟨by norm_num,by norm_num⟩
  have hK1 := G.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hC0 : 0 ≤ C₀ := zero_le_one.trans h.rays.one_C
  have hA0 : 0 ≤ A₀ := zero_le_one.trans h.rays.one_A
  have hA1 : 0 ≤ A := hA0.trans hA
  have he : 0 ≤ m.ε * (1 / 64) ^ r := mul_nonneg m.pos.le (by positivity)
  have hε : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hu : 0 ≤ u := capSize_nonneg c hA1 he k
  have hΛ := c.Λ_pos.le
  obtain ⟨s1,s2⟩ := plain_symbol h r
  have hP : 0 ≤ plainConstant K C₀ := by
    rw [plainConstant]
    positivity
  have m1 : AEMeasurable H G.V := G.ae_borel (c.signed_borel e s1)
  -- the second norm
  have n2 : eLpNorm H 2 G.V ≤ ENNReal.ofReal (C₀ * u) := by
    have h1 := h.rays.bulk e (-1) ha k r 0 ⟨by norm_num,by norm_num⟩
    have h2 : (fun p θ => G.b p θ ^ (0:ℤ) * G.symbol m r p θ) = G.symbol m r := by
      funext p θ
      rw [zpow_zero,one_mul]
    rw [h2] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (rank_le_capSize c hA0 hA hC0 he k))
  -- the supremum
  have nt : eLpNorm (c.absolute (-1) k (G.symbol m r)) ⊤ G.V ≤
      ENNReal.ofReal (64 * K * u * c.Λ) := by
    refine (c.bulk_bound s1 ha k le_top (N := ENNReal.ofReal (K * (m.ε * (1 / 64) ^ r)))
      fun θ hθ => ?_).trans ?_
    · refine (eLpNorm_le_of_ae_bound (C := K * (m.ε * (1 / 64) ^ r))
        (G.ae_slab.mono fun p hp => s2 p hp θ hθ)).trans_eq ?_
      rw [ENNReal.toReal_top,inv_zero,ENNReal.rpow_zero,one_mul]
    · rw [← ENNReal.ofReal_mul' (mul_nonneg hK0 he)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := rank_le_capSize c hK0 hK zero_le_one he k
      rw [one_mul] at h1
      have h2 : (K * c.c) ^ k * (m.ε * (1 / 64) ^ r) * c.γ ≤ u := by
        refine le_trans ?_ h1
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ he) c.γ_nonneg
        rw [rank,one_mul]
        exact le_mul_of_one_le_right (pow_nonneg (mul_nonneg hK0 c.pos.le) k)
          (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      calc 64 * ((K * c.c) ^ k * c.Λ * c.γ) * (K * (m.ε * (1 / 64) ^ r)) =
            64 * K * c.Λ * ((K * c.c) ^ k * (m.ε * (1 / 64) ^ r) * c.γ) := by ring
        _ ≤ 64 * K * c.Λ * u := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
  have nt' : eLpNorm H ⊤ G.V ≤ ENNReal.ofReal (64 * K * u * c.Λ) := by
    refine (eLpNorm_mono_enorm_ae (G.ae_slab.mono fun p hp => ?_)).trans nt
    rw [enorm_eq_self]
    exact c.signed_le e hp
  -- the product with the scalar at the centre
  have n1 : eLpNorm (fun p => ‖G.size p (G.chi p c.ν)‖ₑ * ‖H p‖ₑ) 2 G.V ≤
      ENNReal.ofReal (√(2 * K) * K * C₀ * u) := by
    have hM : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖G.size p (G.chi p c.ν)‖ₑ) :=
      (c.symbol_size.at c.center_mem).enorm
    have hZ : Measurable ((Icc 0 S ×ˢ univ).restrict fun p => ‖H p‖ₑ) :=
      (c.signed_borel e s1).enorm
    have q1 : (G.chart c.ν).Q (fun p => G.size p (G.chi p c.ν)) ≤ ENNReal.ofReal K :=
      (le_self_add.trans h.first.centre).trans
        (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK0 hε))
    have q2 : (G.chart c.ν).R H ≤ ENNReal.ofReal (C₀ * u) :=
      (h.rays.strong e (-1) ha k r).trans
        (ENNReal.ofReal_le_ofReal (rank_le_capSize c hA0 hA hC0 he k))
    refine ((G.products c.ν hM hZ).2.1.trans (mul_le_mul_right (mul_le_mul' q1 q2) _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hK0,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  have hl1 : C₀ * u + √(2 * K) * K * C₀ * u ≤ plainConstant K C₀ * u := by
    have : 0 ≤ 64 * K * u := by positivity
    rw [plainConstant]
    linarith
  have hl2 : 64 * K * u * c.Λ ≤ plainConstant K C₀ * u * c.Λ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hu) hΛ
    have : 0 ≤ √(2 * K) * K * C₀ := by positivity
    rw [plainConstant]
    linarith
  have hsum : eLpNorm H 2 G.V + eLpNorm (fun p => ‖G.size p (G.chi p c.ν)‖ₑ * ‖H p‖ₑ) 2 G.V ≤
      ENNReal.ofReal (plainConstant K C₀ * u) := by
    refine (add_le_add n2 n1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hl1
  have ntop := nt'.trans (ENNReal.ofReal_le_ofReal hl2)
  refine ⟨m1,c.converges s1 ENNReal.top_ne_zero (nt.trans_lt ENNReal.ofReal_lt_top).ne,hsum,ntop,?_⟩
  exact (third_sup m1.norm).trans ((mul_le_mul' (ENNReal.rpow_le_rpow
    (le_self_add.trans hsum) (by norm_num)) (ENNReal.rpow_le_rpow ntop (by norm_num))).trans_eq
      (third_powers (mul_nonneg hP hu) hΛ))

end Curvature.Aggregation.CapTransfer
