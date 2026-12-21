import Curvature.Registration.Threshold

/-!
# Numerical parameters for the terminal comparison

Definition 125.9 (`st:fd188-1:parameters`). All constants are fixed by
the single comparison factor M before choosing the extension, physical
window, centre, scale or sign. The smallness constant is the threshold
of Definition 32.26 evaluated at the indicated parameters.
-/

open scoped Real
noncomputable section

namespace Curvature.Registration

structure FamilyParameters where
  M : ℝ
  one_le : 1 ≤ M

namespace FamilyParameters
variable (p : FamilyParameters)

def A := 2 * p.M
def α := (64 * √p.A)⁻¹
def Rin := p.α
def R₁ := 2 * p.α
def RU := 5 * p.α / 2
def RV := 11 * p.α / 4
def R₂ := 3 * p.α
def R₀ := 4 * p.α
def θ := p.α

def N₀ := 2 * √p.A
def C₀ := 3 * √p.A
def cb := p.C₀ + 1
def Cb := max p.N₀ (5 * p.C₀) + 2
def C : ℝ := 4

def c := min (1/12) (min (p.R₀ / (2 * p.Cb)) (min ((p.R₀-p.R₂) / (2 * p.Cb))
  (min ((p.R₂-p.RV) / (2 * (1+p.N₀))) (min ((p.R₁-p.Rin) / (2 * C * p.cb)) (1 / (4*C))))))

def ε₀ := Threshold.ε₀ p.R₀ p.θ p.A p.N₀
def ηg := min 1 (min (24 * p.A ^ (3/2 : ℝ))⁻¹ (p.ε₀ / 7))

/-- The two radii are multiples of the harmonic scale r/4. -/
def ρ₁ := 4 * p.α / (2 * √p.A)
def ρ₂ := 4 * √p.A * p.R₂

theorem A_ge : 1 ≤ p.A := by unfold A; linarith [p.one_le]
theorem A_pos : 0 < p.A := zero_lt_one.trans_le p.A_ge
theorem α_pos : 0 < p.α := inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr p.A_pos))

theorem radii : 0 < p.Rin ∧ p.Rin < p.R₁ ∧ p.R₁ < p.RU ∧ p.RU < p.RV ∧
    p.RV < p.R₂ ∧ p.R₂ < p.R₀ ∧ 0 < p.θ := by
  unfold Rin R₁ RU RV R₂ R₀ θ
  constructor
  · exact p.α_pos
  repeat' first | constructor | linarith [p.α_pos]

theorem N₀_pos : 0 < p.N₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr p.A_pos)
theorem C₀_pos : 0 < p.C₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr p.A_pos)
theorem cb_pos : 0 < p.cb := add_pos p.C₀_pos one_pos
theorem Cb_pos : 0 < p.Cb :=
  add_pos (lt_max_of_lt_left p.N₀_pos) (by norm_num)
theorem C_pos : 0 < C := by norm_num [C]

theorem c_pos : 0 < p.c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,_⟩ := p.radii
  have hr := h₀.trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))))
  have hC := p.Cb_pos
  have hc := p.cb_pos
  have hn := p.N₀_pos
  have h := C_pos
  exact lt_min (by norm_num) (lt_min (div_pos hr (by positivity))
    (lt_min (div_pos (sub_pos.mpr h₅) (by positivity))
      (lt_min (div_pos (sub_pos.mpr h₄) (by positivity))
        (lt_min (div_pos (sub_pos.mpr h₁) (by positivity)) (by positivity)))))

theorem ε₀_pos : 0 < p.ε₀ := Threshold.positive
  (mul_pos (by norm_num) p.α_pos) p.α_pos p.A_ge p.N₀_pos

theorem ηg_pos : 0 < p.ηg := by
  have ha := p.A_pos
  have he := p.ε₀_pos
  unfold ηg
  positivity

theorem scales_pos : 0 < p.ρ₁ ∧ 0 < p.ρ₂ := by
  have ha := p.A_pos
  have hb := p.α_pos
  unfold ρ₁ ρ₂ R₂
  constructor <;> positivity

theorem c_bounds {d : ℝ} : d ≤ p.c ↔ d ≤ 1/12 ∧ d ≤ p.R₀ / (2 * p.Cb) ∧
    d ≤ (p.R₀-p.R₂) / (2 * p.Cb) ∧ d ≤ (p.R₂-p.RV) / (2 * (1+p.N₀)) ∧
    d ≤ (p.R₁-p.Rin) / (2 * C * p.cb) ∧ d ≤ 1 / (4*C) := by
  simp only [c,le_min_iff]

theorem ηg_bounds {η : ℝ} :
    η ≤ p.ηg ↔ η ≤ 1 ∧ η ≤ (24 * p.A ^ (3/2 : ℝ))⁻¹ ∧ η ≤ p.ε₀ / 7 := by
  simp only [ηg,le_min_iff]

theorem harmonic_scales (r : ℝ) :
    p.ρ₁ * (r/4) = r * p.α / (2 * √p.A) ∧
    p.ρ₂ * (r/4) = r * √p.A * p.R₂ := by
  unfold ρ₁ ρ₂
  constructor <;> ring

/-- Inserter for the terminal matched data. The physical duration is
d. The separate reference strip has length 4d. -/
def terminal {d η : ℝ} (hd : 0 < d) (hη : 0 < η) : CapParameters where
  σ := -1
  ℓ := d
  M := p.A
  η := 6*η
  κ := η
  R₀ := p.R₀
  θ := p.θ
  C₀ := p.C₀
  C₁ := p.N₀
  Cb := p.Cb
  sign := Or.inl rfl
  length_pos := hd
  one_le := p.A_ge
  eta_nonneg := by positivity
  kappa_nonneg := hη.le
  radius_pos := mul_pos (by norm_num) p.α_pos
  theta_pos := p.α_pos
  speed_pos := p.C₀_pos
  rate_pos := p.N₀_pos
  margin := by unfold Cb; linarith

theorem terminal_bounds {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hu : d ≤ p.c) (hv : η ≤ p.ηg) :
    let q := p.terminal hd hη
    q.ℓ ≤ q.c ∧ q.κ + q.η ≤ q.ε₀ ∧ C * d ≤ 1 / 4 := by
  obtain ⟨ht,hr,_,_,_,hc⟩ := p.c_bounds.mp hu
  have he := (p.ηg_bounds.mp hv).2.2
  exact ⟨le_min ht hr,show η + 6*η ≤ p.ε₀ by linarith,by unfold C at hc ⊢; linarith⟩

theorem scale_values : p.ρ₁ = 1 / (32*p.A) ∧ p.ρ₂ = 3/16 := by
  have h := p.A_pos
  have h' := Real.sqrt_pos.mpr h
  unfold ρ₁ ρ₂ R₂ α
  constructor
  · field_simp
    nlinarith [Real.sq_sqrt h.le]
  · field_simp
    ring

theorem chart_margin : p.R₀ + p.θ < 1/4 := by
  have hs : 1 ≤ √p.A := by
    simpa using Real.sqrt_le_sqrt p.A_ge
  have hα : p.α ≤ 1/64 := by
    rw [α,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold R₀ θ
  linarith

theorem transport_bounds {d : ℝ} (hd : 0 < d) (hu : d ≤ p.c) :
    p.R₂ < p.R₀ - p.Cb*d ∧ p.N₀*d ≤ p.α/8 ∧
    p.Rin + (p.N₀ + p.Cb)*d < p.R₀ ∧ p.RV + p.N₀*d < p.R₂ ∧
    p.Rin + p.N₀*d < p.R₁ := by
  obtain ⟨_,_,h₁,h₂,_,_⟩ := p.c_bounds.mp hu
  have hC := p.Cb_pos
  have hN := p.N₀_pos
  rw [le_div_iff₀ (by positivity)] at h₁ h₂
  unfold Rin R₁ RV R₂ R₀ at *
  constructor
  · linarith [p.α_pos]
  repeat' first | constructor | linarith [p.α_pos]

end FamilyParameters
end Curvature.Registration
