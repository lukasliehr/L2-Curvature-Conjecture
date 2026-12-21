import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Registration.Physical
import Curvature.Registration.Graph.Basic
import Curvature.Einstein.Spacetime

/-!
# Signed cap parameters and the terminal boxes

Definitions 32.15 and 32.17 (`st:fm034-2:matched-data`,
`st:fd034-2:terminal-setting`). The physical and reference clocks
both increase in their original orientations. Only their intervals
are specified using the sign.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Scalar (Target)

structure CapParameters where
  σ : ℝ
  ℓ : ℝ
  M : ℝ
  η : ℝ
  κ : ℝ
  R₀ : ℝ
  θ : ℝ
  C₀ : ℝ
  C₁ : ℝ
  Cb : ℝ
  sign : σ = -1 ∨ σ = 1
  length_pos : 0 < ℓ
  one_le : 1 ≤ M
  eta_nonneg : 0 ≤ η
  kappa_nonneg : 0 ≤ κ
  radius_pos : 0 < R₀
  theta_pos : 0 < θ
  speed_pos : 0 < C₀
  rate_pos : 0 < C₁
  margin : max C₁ (5*C₀) + 1 < Cb

namespace CapParameters

variable (p : CapParameters)

def lower := min 0 (p.σ * p.ℓ)
def upper := max 0 (p.σ * p.ℓ)
def unit := uIcc 0 p.σ
def half := uIcc 0 (p.σ / 2)
def side := {z : Target | 0 ≤ p.σ * z 0}

def G := 8 * p.M
def R := p.R₀ + p.θ / 2
def R₂ := p.R₀ + 3 * p.θ / 4
def R₃ := p.R₀ + 7 * p.θ / 8
def c := min (1/12) (p.R₀ / (2*p.Cb))
def b₀ := max (-p.ℓ) (-p.c)
def r (t : ℝ) := p.R + p.Cb * t

def box (J : Set ℝ) (d : ℝ) : Set Target :=
  {z | z 0 ∈ J ∧ ‖Einstein.spacePart z‖ ≤ d}

def Q := box p.half (p.R₀+p.θ)
def Q₁ := box (Icc (-(1/2)) 0) p.R₂

def E (a : ℝ) : Set Temporal.Model := graphDomain a 0 p.r
def Eplus (a : ℝ) : Set Temporal.Model := ballDomain a 0 p.r

theorem Cb_pos : 0 < p.Cb :=
  lt_trans (by linarith [p.rate_pos,le_max_left p.C₁ (5*p.C₀)]) p.margin

theorem R_pos : 0 < p.R := by unfold R; linarith [p.radius_pos,p.theta_pos]
theorem R_lt : p.R < p.R₂ := by unfold R R₂; linarith [p.theta_pos]
theorem R₂_lt : p.R₂ < p.R₃ := by unfold R₂ R₃; linarith [p.theta_pos]
theorem R₃_lt : p.R₃ < p.R₀+p.θ := by unfold R₃; linarith [p.theta_pos]

theorem c_pos : 0 < p.c := lt_min (by norm_num)
  (div_pos p.radius_pos (mul_pos (by norm_num) p.Cb_pos))

theorem b₀_neg : p.b₀ < 0 := max_lt (neg_neg_of_pos p.length_pos) (neg_neg_of_pos p.c_pos)

theorem lower_terminal (hs : p.σ = -1) : p.lower = -p.ℓ := by
  rw [lower,hs,neg_one_mul,min_eq_right (neg_nonpos.mpr p.length_pos.le)]

theorem upper_terminal (hs : p.σ = -1) : p.upper = 0 := by
  rw [upper,hs,neg_one_mul,max_eq_left (neg_nonpos.mpr p.length_pos.le)]

theorem side_terminal (hs : p.σ = -1) : p.side = {z : Target | z 0 ≤ 0} := by
  ext z
  simp [side,hs]

theorem length_eq : p.upper - p.lower = p.ℓ := by
  rcases p.sign with h|h
  · rw [p.lower_terminal h,p.upper_terminal h,zero_sub,neg_neg]
  · simp [lower,upper,h,min_eq_left p.length_pos.le,max_eq_right p.length_pos.le]

theorem mem_box {J : Set ℝ} {d t : ℝ} {x : X} :
    Einstein.point t x ∈ box J d ↔ t ∈ J ∧ ‖x‖ ≤ d := by simp [box]

theorem compact_box {J : Set ℝ} (hJ : IsCompact J) (d : ℝ) : IsCompact (box J d) := by
  have he : box J d = Einstein.spacetime '' (J ×ˢ closedBall (0:X) d) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z 0, Einstein.spacePart z),⟨hz.1,by simpa using hz.2⟩,Einstein.point_spacePart z⟩
    · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      exact mem_box.mpr ⟨ht,by simpa using hx⟩
  rw [he]
  exact (hJ.prod (isCompact_closedBall _ _)).image Einstein.spacetime.continuous

theorem Q_compact : IsCompact p.Q := compact_box isCompact_uIcc _
theorem Q₁_compact : IsCompact p.Q₁ := compact_box isCompact_Icc _

theorem cap_mem {d : ℝ} (hd : d ≤ p.R₀+p.θ) {x : X} (hx : ‖x‖ ≤ d) :
    Einstein.point 0 x ∈ p.Q :=
  mem_box.mpr ⟨left_mem_uIcc,hx.trans hd⟩

theorem origin : (0 : Target) ∈ p.Q := by
  have h := p.cap_mem le_rfl (x := 0) (by rw [norm_zero]; linarith [p.radius_pos,p.theta_pos])
  rwa [show Einstein.point 0 0 = 0 from Einstein.spacetime.map_zero] at h

theorem Q₁_subset (hs : p.σ = -1) : p.Q₁ ⊆ p.Q := by
  have he : p.half = Icc (-(1/2)) 0 := by
    rw [half,hs,uIcc_of_ge (by norm_num),neg_div]
  intro z hz
  exact ⟨he.symm ▸ hz.1,hz.2.trans (p.R₂_lt.trans p.R₃_lt).le⟩

theorem radius_bounds {t : ℝ} (ht : t ∈ Icc p.b₀ 0) :
    p.R/2 ≤ p.r t ∧ p.r t ≤ p.R := by
  have h₁ := (le_max_right (-p.ℓ) (-p.c)).trans ht.1
  have h₂ := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) p.Cb_pos)).mp
    (show p.c ≤ p.R₀/(2*p.Cb) from min_le_right _ _)
  unfold r R
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ p.Cb_pos.le,p.theta_pos]
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.Cb_pos.le ht.2)

end CapParameters
end Curvature.Registration
