import Curvature.TransportCap.Decomposition

/-!
# The split of the transported caps

The assembly of Theorem `st:a17-transport-cap:decomposition`(ii). The three derivatives of the cut
symbol have caps `|χ_ν| U + V`, with `U, V` of the common size `D_k e γ` in the second norm, `U` of
size `D_k Λ^{5/6} e γ` in the sixth norm and the whole cap of size `D_k Λ^{5/12} e γ`.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} {c : Cap G} {m : Localizer Ksh} {a : ℤ} {k : ℕ}
    {P μ : ℝ × Space → Sphere → ℝ} {B κ C E : ℝ} {X Y : ℝ × Space → Sphere → Tensor Space 0 2}

/-- The bounds of (ii) for one expansion, with a common size `E`. -/
theorem Weighted.split_norms (w : c.Weighted m B κ P μ) (h : c.Split m.ε Ksh X Y)
    (hF : c.FirstOrder m.ε) (hE : 0 ≤ E) {g : ℝ × Space → Sphere → ℝ} (e : SliceFrame G.slab)
    (hg : ∀ᵐ p ∂G.V, c.signed e a k g p =
      (G.size p (G.chi p c.ν) : ℂ) • c.signed e a k (c.first m P) p +
        c.signed e a k (c.rest m P μ) p)
    (h1 : eLpNorm (c.signed e a k (c.first m P)) 2 G.V ≤ ENNReal.ofReal E)
    (h2 : eLpNorm (c.signed e a k (c.rest m P μ)) 2 G.V ≤ ENNReal.ofReal E)
    (h3 : eLpNorm (c.signed e a k (c.first m P)) 6 G.V ≤
      ENNReal.ofReal (E * c.Λ ^ (5 / 6 : ℝ))) :
    eLpNorm (c.signed e a k g) 2 G.V ≤
      ENNReal.ofReal ((2 * Ksh + K + 1) * E * c.Λ ^ (5 / 12 : ℝ)) := by
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have hs : 0 ≤ Ksh := zero_le_one.trans m.one_le
  have hε := m.pos.le
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hl : 1 ≤ c.Λ ^ (5 / 12 : ℝ) := Real.one_le_rpow c.one_le (by norm_num)
  have hl0 : 0 ≤ c.Λ ^ (5 / 12 : ℝ) := zero_le_one.trans hl
  let U := c.signed e a k (c.first m P)
  let T := c.signed e a k (c.rest m P μ)
  have mU : AEMeasurable U G.V := G.ae_borel (c.signed_borel e w.borel_first)
  have mT : AEMeasurable T G.V := G.ae_borel (c.signed_borel e w.borel_rest)
  have ms : AEMeasurable (fun p => (G.size p (G.chi p c.ν) : ℂ)) G.V :=
    G.ae_borel (Complex.measurable_ofReal.comp (c.symbol_size.at c.center_mem))
  have n3 : eLpNorm U 3 G.V ≤ ENNReal.ofReal (E * c.Λ ^ (5 / 12 : ℝ)) := by
    refine (third_norm mU.norm).trans ((mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
      (ENNReal.rpow_le_rpow h3 (by norm_num))).trans_eq (half_powers hE c.Λ_pos))
  have n4 := h.product_norm hF (U := U) mU.norm
  have n5 : eLpNorm (c.signed e a k g) 2 G.V ≤
      eLpNorm (fun p => (G.size p (G.chi p c.ν) : ℂ) • U p) 2 G.V + eLpNorm T 2 G.V :=
    (eLpNorm_congr_ae hg).trans_le (eLpNorm_add_le (ms.smul mU).aestronglyMeasurable
      mT.aestronglyMeasurable one_le_two)
  refine n5.trans ((add_le_add (n4.trans (add_le_add (mul_le_mul_right n3 _)
    (mul_le_mul_right h1 _))) h2).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hE]
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 : E ≤ E * c.Λ ^ (5 / 12 : ℝ) := le_mul_of_one_le_right hE hl
  have i2 : 0 ≤ E * c.Λ ^ (5 / 12 : ℝ) := hE.trans i1
  have i3 : Ksh * m.ε * (E * c.Λ ^ (5 / 12 : ℝ)) ≤ Ksh * (E * c.Λ ^ (5 / 12 : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs hε') i2
  have i4 : (Ksh + K) * m.ε * E ≤ (Ksh + K) * (E * c.Λ ^ (5 / 12 : ℝ)) :=
    mul_le_mul (mul_le_of_le_one_right (by positivity) hε') i1 hE (by positivity)
  calc _ ≤ Ksh * (E * c.Λ ^ (5 / 12 : ℝ)) + (Ksh + K) * (E * c.Λ ^ (5 / 12 : ℝ)) +
        E * c.Λ ^ (5 / 12 : ℝ) := add_le_add (add_le_add i3 i4) i1
    _ = _ := by ring

/-- Part (ii) of Theorem `st:a17-transport-cap:decomposition`. The symbols `F₁`, `F₂` do not depend
on the frame. In every frame `U = [F₁]` and `V = [F₂]` are Borel on the slab, and `D_k` is
`C (A c_*)^k (1+k)^4` with `A = max(K,A₀)`. The two ray inputs are used at the same exponent and
rank only. -/
theorem transport_split (K Ksh A₀ C₀ : ℝ) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) (V : Finset ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S : ℝ} (G : Transport S K) (c : Cap G) (m : Localizer Ksh)
      (X Y : ℝ × Space → Sphere → Tensor Space 0 2), c.FirstOrder m.ε → c.Split m.ε Ksh X Y →
      ∀ v ∈ V, ∀ r k : ℕ, ∀ a ∈ Icc (-2:ℤ) 1, ∀ e₀ : SliceFrame G.slab,
        c.R (c.signed e₀ a k fun _ _ => 1) ≤ ENNReal.ofReal (rank A₀ C₀ c.c k * c.γ) →
        c.R (c.signed e₀ a k fun p θ => m.χ₀ p.2 * G.tau p θ) ≤
          ENNReal.ofReal (rank A₀ C₀ c.c k * m.ε * c.γ) →
        ∀ g ∈ G.derived m v r, ∃ F₁ F₂ : ℝ × Space → Sphere → ℝ, c.Symbol F₁ ∧ c.Symbol F₂ ∧
          (∀ᵐ p ∂G.V, c.absolute a k g p < ⊤) ∧ ∀ e : SliceFrame G.slab,
            (Measurable (c.slab.restrict (c.signed e a k F₁)) ∧
              Measurable (c.slab.restrict (c.signed e a k F₂))) ∧
            (∀ᵐ p ∂G.V, c.signed e a k g p =
              (G.size p (G.chi p c.ν) : ℂ) • c.signed e a k F₁ p + c.signed e a k F₂ p) ∧
            eLpNorm (c.signed e a k F₁) 2 G.V + eLpNorm (c.signed e a k F₂) 2 G.V ≤
              ENNReal.ofReal (rank (max K A₀) C c.c k * (m.ε * (1 / 64) ^ r) * c.γ) ∧
            eLpNorm (c.signed e a k F₁) 6 G.V ≤ ENNReal.ofReal
              (rank (max K A₀) C c.c k * c.Λ ^ (5 / 6 : ℝ) * (m.ε * (1 / 64) ^ r) * c.γ) ∧
            eLpNorm (c.signed e a k g) 2 G.V ≤ ENNReal.ofReal
              (rank (max K A₀) C c.c k * c.Λ ^ (5 / 12 : ℝ) * (m.ε * (1 / 64) ^ r) * c.γ) := by
  obtain ⟨B,hB,hw⟩ := exists_weighted K Ksh V
  let C₁ : ℝ := max (4 * (Ksh + K)) (Ksh ^ 2)
  let D₁ : ℝ := 4 * B ^ 2 * C₁ * secondConstant K C₁
  let D : ℝ := 2 * D₁ + 2 * K ^ 2 * B + 4 * B ^ 2 * C₁ * (64 * Ksh)
  refine ⟨max 1 ((2 * Ksh + K + 2) * D * C₀),le_max_left _ _,
    fun {S} G c m X Y hF hs v hv r k a ha e₀ r1 r2 g hg => ?_⟩
  obtain ⟨P,μ,w,he⟩ := hw G c m hF v hv r g hg
  have hK := G.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsh := m.one_le
  have hsh0 : 0 ≤ Ksh := zero_le_one.trans hsh
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hε := m.pos.le
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hκ : (0:ℝ) ≤ (1 / 64) ^ r := by positivity
  have hC₁ : 1 ≤ C₁ := le_max_of_le_left (by linarith)
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hD₁ : 0 ≤ D₁ := by
    simp only [D₁,secondConstant]
    positivity
  have hD : 0 ≤ D := by positivity
  have hT : c.Test m.ε C₁ := hs.test hF hε hsh
  obtain ⟨w0,w1,w2⟩ := c.rank_bounds hA₀ hC₀ k
  set W := rank (max K A₀) C₀ c.c k * c.γ with hW
  set q := m.ε * (1 / 64) ^ r with hq
  have hq0 : 0 ≤ q := mul_nonneg hε hκ
  have hE : 0 ≤ D * q * W := by positivity
  have hn := w.second_norms hF hT hB hκ hC₁ ha k
  obtain ⟨f1,n1⟩ := hn (c.first m P) (.inl rfl)
  obtain ⟨f2,-⟩ := hn (c.second m μ) (.inr (.inl rfl))
  obtain ⟨f3,n3⟩ := hn (c.third m P μ) (.inr (.inr rfl))
  have hx : ∀ᵐ p ∂G.V, c.absolute a k g p < ⊤ ∧ ∀ e : SliceFrame G.slab,
      c.signed e a k g p = (G.size p (G.chi p c.ν) : ℂ) • c.signed e a k (c.first m P) p +
        c.signed e a k (c.rest m P μ) p ∧
      c.signed e a k (c.rest m P μ) p = ((-G.d p c.ν : ℝ) : ℂ) • c.signed e a k (c.second m μ) p +
        c.signed e a k (c.third m P μ) p := by
    filter_upwards [f1,f2,f3,G.ae_slab] with p h1 h2 h3 hp
    exact w.signed_expansion (he p hp) hp h1 h2 h3
  refine ⟨c.first m P,c.rest m P μ,w.borel_first,w.borel_rest,hx.mono fun _ h => h.1,fun e => ?_⟩
  -- the ray inputs in the frame `e`
  have r1' : c.R (c.signed e a k fun _ _ => 1) + ENNReal.ofReal (c.base k) ≤
      ENNReal.ofReal (2 * W) := by
    rw [c.ray_frame e e₀,two_mul,ENNReal.ofReal_add w0 w0]
    exact add_le_add (r1.trans (ENNReal.ofReal_le_ofReal w1)) (ENNReal.ofReal_le_ofReal w2)
  have r2' : c.R (c.signed e a k fun p θ => m.χ₀ p.2 * G.tau p θ) ≤ ENNReal.ofReal W := by
    rw [c.ray_frame e e₀]
    refine r2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ rank A₀ C₀ c.c k * c.γ := by
      have h2 := zero_le_one.trans hA₀
      have h3 := zero_le_one.trans hC₀
      have h4 := c.pos.le
      have h5 := c.γ_nonneg
      unfold rank
      positivity
    calc rank A₀ C₀ c.c k * m.ε * c.γ = rank A₀ C₀ c.c k * c.γ * m.ε := by ring
      _ ≤ rank A₀ C₀ c.c k * c.γ := mul_le_of_le_one_right h1 hε'
      _ ≤ W := w1
  have hm {x y : ℝ} {R : ℝ≥0∞} (hx : 0 ≤ x) (hR : R ≤ ENNReal.ofReal y) :
      ENNReal.ofReal x * R ≤ ENNReal.ofReal (x * y) := by
    rw [ENNReal.ofReal_mul hx]
    exact mul_le_mul_right hR _
  have hz : 0 ≤ 4 * B ^ 2 * C₁ * (1 / 64) ^ r * secondConstant K C₁ * m.ε := by
    have : 0 ≤ D₁ * q := mul_nonneg hD₁ hq0
    refine this.trans_eq ?_
    simp only [D₁,hq]
    ring
  have hl : 4 * B ^ 2 * C₁ * (1 / 64) ^ r * secondConstant K C₁ * m.ε * (2 * W) =
      2 * D₁ * q * W := by
    simp only [D₁,hq]
    ring
  have hX : 0 ≤ 4 * B ^ 2 * C₁ * (64 * Ksh) := by positivity
  have hY : 0 ≤ 2 * K ^ 2 * B := by positivity
  have hqW : 0 ≤ q * W := mul_nonneg hq0 w0
  have i1 : eLpNorm (c.signed e a k (c.first m P)) 2 G.V ≤ ENNReal.ofReal (D * q * W) := by
    refine (n1 e).trans ((hm hz r1').trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hl]
    have := mul_nonneg hX hqW
    have := mul_nonneg hY hqW
    simp only [D]
    linarith
  have i2 : eLpNorm (c.signed e a k (c.rest m P μ)) 2 G.V ≤ ENNReal.ofReal (D * q * W) := by
    have m2 : AEStronglyMeasurable (fun p => ((-G.d p c.ν : ℝ) : ℂ) •
        c.signed e a k (c.second m μ) p) G.V := by
      have h1 : AEMeasurable (fun p => ((-G.d p c.ν : ℝ) : ℂ)) G.V :=
        G.ae_borel (Complex.measurable_ofReal.comp (c.symbol_d.at c.center_mem).neg)
      have h2 : AEMeasurable (c.signed e a k (c.second m μ)) G.V :=
        G.ae_borel (c.signed_borel e w.borel_second)
      exact (h1.smul h2).aestronglyMeasurable
    have m3 : AEStronglyMeasurable (c.signed e a k (c.third m P μ)) G.V :=
      (G.ae_borel (c.signed_borel e w.borel_third)).aestronglyMeasurable
    refine ((eLpNorm_congr_ae (hx.mono fun p h => (h.2 e).2)).trans_le
      (eLpNorm_add_le m2 m3 one_le_two)).trans ((add_le_add
        ((w.cross_norm hF hB hκ e).trans (hm (by positivity) r2'))
          ((n3 e).trans (hm hz r1'))).trans ?_)
    rw [hl,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg hX hqW
    simp only [D]
    linarith
  have i3 : eLpNorm (c.signed e a k (c.first m P)) 6 G.V ≤
      ENNReal.ofReal (D * q * W * c.Λ ^ (5 / 6 : ℝ)) := by
    have h0 : 0 ≤ c.Λ ^ (5 / 6 : ℝ) := Real.rpow_nonneg c.Λ_pos.le _
    refine (w.sixth_norm hs hB hκ hC₁ ha k e).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ h0))
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hq0) w2 (c.base_nonneg k) (by positivity)
    simp only [D]
    linarith
  have i4 := w.split_norms hs hF hE e (hx.mono fun p h => (h.2 e).1) i1 i2 i3
  -- the common factor
  have hR : (2 * Ksh + K + 2) * (D * q * W) ≤
      rank (max K A₀) (max 1 ((2 * Ksh + K + 2) * D * C₀)) c.c k * q * c.γ := by
    have h1 : 0 ≤ (max K A₀ * c.c) ^ k * (1 + k) ^ 4 * q * c.γ := by
      have h2 : 0 ≤ max K A₀ := hK0.trans (le_max_left _ _)
      have h4 := c.pos.le
      have h5 := c.γ_nonneg
      positivity
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 ((2 * Ksh + K + 2) * D * C₀)) h1
    calc (2 * Ksh + K + 2) * (D * q * W) = (2 * Ksh + K + 2) * D * C₀ *
          ((max K A₀ * c.c) ^ k * (1 + k) ^ 4 * q * c.γ) := by
          rw [hW,rank]
          ring
      _ ≤ _ := h2
      _ = _ := by
          rw [rank]
          ring
  have hu {x l : ℝ} (hx : x ≤ 2 * Ksh + K + 2) (hl : 0 ≤ l) : x * (D * q * W) * l ≤
      rank (max K A₀) (max 1 ((2 * Ksh + K + 2) * D * C₀)) c.c k * l * q * c.γ := by
    refine ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hx hE).trans hR)
      hl)).trans_eq ?_
    ring
  refine ⟨⟨c.signed_borel e w.borel_first,c.signed_borel e w.borel_rest⟩,
    hx.mono fun p h => (h.2 e).1,(add_le_add i1 i2).trans ?_,
    i3.trans (ENNReal.ofReal_le_ofReal ?_),i4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [← ENNReal.ofReal_add hE hE]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hu (x := 2) (by linarith) zero_le_one
    linarith
  · have := hu (x := 1) (by linarith) (Real.rpow_nonneg c.Λ_pos.le (5 / 6 : ℝ))
    rwa [one_mul] at this
  · exact hu (by linarith) (Real.rpow_nonneg c.Λ_pos.le (5 / 12 : ℝ))

end Cap

end Curvature.TransportCap
