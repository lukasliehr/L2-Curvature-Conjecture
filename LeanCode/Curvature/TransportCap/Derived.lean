import Curvature.TransportCap.Second

/-!
# One expansion for the three derivatives

Step 1 of Theorem `st:a17-transport-cap:decomposition`. For `L(b^v f)`, `b^v Lf` and `b^v(Lf + d f)`
the weight of `d τ` is `M` with `ϵ = 1`, `M` with `ϵ = 0` and `M - P` with `ϵ = 0`. The three terms
`F₁`, `F₂`, `F₃` have the bounds of `Terms`, uniformly in the degree.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab

/-- The three derivatives `L(b^v f)`, `b^v Lf` and `b^v(Lf + d f)` of the cut symbol
`f = χ₀ τ (b-1)^r`. -/
def Transport.derived {S K Ksh : ℝ} (G : Transport S K) (m : Localizer Ksh) (v : ℝ) (r : ℕ) :
    Set (ℝ × Space → Sphere → ℝ) :=
  {fun p θ => G.along (fun q => G.b q θ ^ v * G.symbol m r q θ) p θ,
    fun p θ => G.b p θ ^ v * G.along (fun q => G.symbol m r q θ) p θ,
    fun p θ => G.b p θ ^ v * (G.along (fun q => G.symbol m r q θ) p θ +
      G.d p θ * G.symbol m r p θ)}

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} (c : Cap G) (m : Localizer Ksh)
    {P μ : ℝ × Space → Sphere → ℝ} {B κ C : ℝ} {p : ℝ × Space} {θ : Sphere}

/-- The bounds of the two weights, of `Lχ₀` and of `τ` on the cap. -/
structure Weighted (B κ : ℝ) (P μ : ℝ × Space → Sphere → ℝ) : Prop where
  borel_P : c.Symbol P
  borel_μ : c.Symbol μ
  P_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |P p θ| ≤ B * κ
  P_inc : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
    |P p θ - P p c.ν| ≤ B * κ * (m.ε * c.δ)
  μ_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |μ p θ| ≤ B * κ
  μ_inc : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
    |μ p θ - μ p c.ν| ≤ B * κ * (m.ε * c.δ)
  slope_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |G.cutSlope m p θ| ≤ B
  slope_inc : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
    |G.cutSlope m p θ - G.cutSlope m p c.ν| ≤ B * c.δ
  tau_le : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |G.tau p θ| ≤ B * m.ε

/-- The three derivatives have the same expansion, with weights bounded uniformly in the degree. -/
theorem exists_weighted (K Ksh : ℝ) (V : Finset ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {S : ℝ} (G : Transport S K) (c : Cap G) (m : Localizer Ksh), c.FirstOrder m.ε →
      ∀ v ∈ V, ∀ (r : ℕ), ∀ g ∈ G.derived m v r, ∃ P μ : ℝ × Space → Sphere → ℝ,
        c.Weighted m B ((1 / 64) ^ r) P μ ∧ ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, g p θ =
          G.cutSlope m p θ * P p θ * G.tau p θ - m.χ₀ p.2 * P p θ * G.size p (G.chi p θ) ^ 2 -
            m.χ₀ p.2 * μ p θ * G.d p θ * G.tau p θ := by
  obtain ⟨B,hB,h⟩ := weight_bounds K Ksh V
  refine ⟨2 * B,by linarith,fun {S} G c m hF v hv r g hg => ?_⟩
  obtain ⟨h1,h2,-,-⟩ := h G c m hF
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hκ : (0:ℝ) < (1 / 64) ^ r := by positivity
  have hδ := c.δ_pos.le
  have hε := m.pos.le
  have b1 : B * (1 / 64) ^ r ≤ 2 * B * (1 / 64) ^ r := by gcongr; linarith
  have b2 : B * (1 / 64) ^ r * (m.ε * c.δ) ≤ 2 * B * (1 / 64) ^ r * (m.ε * c.δ) := by gcongr
  have b3 : B * c.δ ≤ 2 * B * c.δ := by gcongr; linarith
  have b4 : B * m.ε ≤ 2 * B * m.ε := by gcongr; linarith
  have he (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
      G.tau p θ ^ 2 / 2 + G.size p (G.hat p θ) ^ 2 = G.size p (G.chi p θ) ^ 2 := by
    rw [G.size_chi hp θ,add_comm]
  -- the case of the weight `M`
  have basic {ϵ : ℝ} (hϵ : ϵ ∈ ({0,1} : Set ℝ)) :
      c.Weighted m (2 * B) ((1 / 64) ^ r) (G.weightP v r) (G.weightM ϵ v r) :=
    { borel_P := c.symbol_weightP v r
      borel_μ := c.symbol_weightM ϵ v r
      P_le := fun p hp θ hθ => ((h1 v hv r ϵ hϵ p hp θ hθ).1.1).trans b1
      P_inc := fun p hp θ hθ => ((h1 v hv r ϵ hϵ p hp θ hθ).1.2).trans b2
      μ_le := fun p hp θ hθ => ((h1 v hv r ϵ hϵ p hp θ hθ).2.1).trans b1
      μ_inc := fun p hp θ hθ => ((h1 v hv r ϵ hϵ p hp θ hθ).2.2).trans b2
      slope_le := fun p hp θ hθ => ((h2 p hp θ hθ).1).trans (by linarith)
      slope_inc := fun p hp θ hθ => ((h2 p hp θ hθ).2.1).trans b3
      tau_le := fun p hp θ hθ => ((h2 p hp θ hθ).2.2).trans b4 }
  rcases hg with rfl | rfl | rfl
  · refine ⟨_,_,basic (ϵ := 1) (.inr rfl),fun p hp θ => ?_⟩
    rw [← he p hp θ]
    exact Transport.weighted_identity m hp θ v r
  · refine ⟨_,_,basic (ϵ := 0) (.inl rfl),fun p hp θ => ?_⟩
    rw [← he p hp θ]
    exact Transport.unweighted_identity m hp θ v r
  · have w := basic (ϵ := 0) (.inl rfl)
    refine ⟨_,fun p θ => G.weightM 0 v r p θ - G.weightP v r p θ,
      { w with
        borel_μ := Measurable.sub w.borel_μ w.borel_P
        μ_le := fun p hp θ hθ => ?_
        μ_inc := fun p hp θ hθ => ?_ },fun p hp θ => ?_⟩
    · obtain ⟨⟨h3,-⟩,⟨h4,-⟩⟩ := h1 v hv r 0 (.inl rfl) p hp θ hθ
      exact (abs_sub _ _).trans (by linarith)
    · obtain ⟨⟨-,h3⟩,⟨-,h4⟩⟩ := h1 v hv r 0 (.inl rfl) p hp θ hθ
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (by linarith)
    · have h5 := Transport.unweighted_identity (G := G) m hp θ v r
      rw [← he p hp θ]
      change G.b p θ ^ v * (_ + G.d p θ * (m.χ₀ p.2 * G.tau p θ * (G.b p θ - 1) ^ r)) = _
      rw [mul_add,h5]
      simp only [Transport.weightP]
      ring

/-- The term `F₁ = -χ₀ P R`. -/
def first (P : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  -(m.χ₀ p.2 * P p θ * remainder (G.size p (G.chi p θ)) (G.size p (G.chi p c.ν)))

/-- The term `F₂ = χ₀ m_ν τ`. -/
def second (μ : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  m.χ₀ p.2 * μ p c.ν * G.tau p θ

/-- The term `F₃ = q P τ - χ₀ (m d - m_ν d_ν) τ - χ₀ P E`. -/
def third (P μ : ℝ × Space → Sphere → ℝ) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  G.cutSlope m p θ * P p θ * G.tau p θ -
    m.χ₀ p.2 * (μ p θ * G.d p θ - μ p c.ν * G.d p c.ν) * G.tau p θ -
      m.χ₀ p.2 * P p θ * defect (G.size p (G.chi p θ)) (G.size p (G.chi p c.ν))

namespace Weighted

variable {c m} (w : c.Weighted m B κ P μ)
include w

theorem borel_first : c.Symbol (c.first m P) :=
  (((c.symbol_cut m).mul w.borel_P).mul (remainder_measurable.comp
    (Measurable.prodMk c.symbol_size c.symbol_size.centre))).neg

theorem borel_second : c.Symbol (c.second m μ) :=
  ((c.symbol_cut m).mul w.borel_μ.centre).mul c.symbol_tau

theorem borel_third : c.Symbol (c.third m P μ) :=
  (((Measurable.mul (c.symbol_slope m) w.borel_P).mul c.symbol_tau).sub
    (((c.symbol_cut m).mul ((Measurable.mul w.borel_μ c.symbol_d).sub
      (Measurable.mul w.borel_μ.centre c.symbol_d.centre))).mul c.symbol_tau)).sub
        (((c.symbol_cut m).mul w.borel_P).mul (defect_measurable.comp
          (Measurable.prodMk c.symbol_size c.symbol_size.centre)))

variable (hB : 1 ≤ B) (hκ : 0 ≤ κ) (hC : 1 ≤ C)
include hB hκ hC

/-- The terms at the centre and the size of the first term. -/
theorem values (hp : p.1 ∈ Icc 0 S) (hθ : θ ∈ c.cap) :
    |c.first m P p c.ν| ≤ 4 * B ^ 2 * C * κ * |G.size p (G.chi p c.ν)| ∧
      |c.second m μ p c.ν| ≤ 4 * B ^ 2 * C * κ * |G.size p (G.chi p c.ν)| ∧
      |c.third m P μ p c.ν| ≤ 4 * B ^ 2 * C * κ * |G.size p (G.chi p c.ν)| ∧
      |c.first m P p θ| ≤ 4 * B ^ 2 * C * κ * |G.size p (G.chi p θ)| := by
  have h1 := (tau_size (G := G) hp c.ν c.ν).1
  rw [abs_of_nonneg (size_nonneg _)] at h1
  exact term_values hB hκ hC (m.range p.2) (w.P_le p hp θ hθ) (w.P_le p hp c.ν c.center_mem)
    (w.μ_le p hp c.ν c.center_mem) (w.slope_le p hp c.ν c.center_mem) (length_nonneg _)
    (length_nonneg _) h1

/-- The increments of the terms are bounded by the majorant. -/
theorem increments (hp : p.1 ∈ Icc 0 S) (hθ : θ ∈ c.cap) :
    |c.first m P p θ - c.first m P p c.ν| ≤ 4 * B ^ 2 * C * κ * c.major m.ε C p θ ∧
      |c.second m μ p θ - c.second m μ p c.ν| ≤ 4 * B ^ 2 * C * κ * c.major m.ε C p θ ∧
      |c.third m P μ p θ - c.third m P μ p c.ν| ≤ 4 * B ^ 2 * C * κ * c.major m.ε C p θ := by
  have hε := m.pos.le
  have hε' : m.ε ≤ 1 := m.le.trans (by norm_num)
  have hδ := c.δ_pos.le
  have hx : 0 ≤ G.size p (G.chi p θ) := length_nonneg _
  have hy : 0 ≤ G.size p (G.chi p c.ν) := length_nonneg _
  have hj : 0 ≤ c.jump p θ := length_nonneg _
  have hh : |G.size p (G.chi p θ) - G.size p (G.chi p c.ν)| ≤ c.jump p θ := length_sub_abs _ _
  obtain ⟨h1,h2⟩ := tau_size (G := G) hp θ c.ν
  rw [abs_of_nonneg hx] at h1
  have h3 : |G.tau p θ - G.tau p c.ν| ≤ 2 * c.jump p θ := by
    rwa [abs_of_nonneg (size_nonneg _)] at h2
  have hs := m.range p.2
  have p1 := w.P_le p hp θ hθ
  have p2 := w.P_le p hp c.ν c.center_mem
  have p3 := w.P_inc p hp θ hθ
  have m2 := w.μ_le p hp c.ν c.center_mem
  exact ⟨first_increment hB hκ hε hε' hδ hC hs p2 p3 hx hy hh,
    second_increment hB hκ hC hs m2 hj h3,
    third_increment hB hκ hε hε' hδ hC hs p1 p2 p3 m2 (w.μ_inc p hp θ hθ) (w.slope_le p hp θ hθ)
      (w.slope_le p hp c.ν c.center_mem) (w.slope_inc p hp θ hθ) (w.tau_le p hp θ hθ) hx hy hh h1
        h3⟩

end Weighted

/-- The expansion `|χ_ν| F₁ - d_ν F₂ + F₃`. -/
theorem expansion_eq (p : ℝ × Space) (θ : Sphere) :
    G.cutSlope m p θ * P p θ * G.tau p θ - m.χ₀ p.2 * P p θ * G.size p (G.chi p θ) ^ 2 -
      m.χ₀ p.2 * μ p θ * G.d p θ * G.tau p θ = G.size p (G.chi p c.ν) * c.first m P p θ +
        -(G.d p c.ν * c.second m μ p θ) + c.third m P μ p θ :=
  term_sum (length_nonneg _) (length_nonneg _)

end Cap

end Curvature.TransportCap
