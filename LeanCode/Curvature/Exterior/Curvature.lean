import Curvature.Exterior.Curvature.Frame
import Curvature.Exterior.Curvature.Model
import Curvature.Exterior.Curvature.Pullback
import Curvature.Exterior.GraphFields.Centre

/-!
# Curvature in a comparison chart

Lemma 70.14 (`st:fd094-1:curvature`). The observer frame at the
physical point is pushed into the model, with the same operator bound
in every slot. The proof works in each ambient extension of the normal
metric. It therefore includes every ambient derivative at both caps.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.CurvatureModel

open Einstein (X SpatialVector point metric)
open Einstein.BottomConstraints (NormalExtension ambient)
open GraphFields (centreTime centre_time centre_placement)

variable {p : Parameters} {η τ M t : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {z : X}

def frameCost (m : ℕ) (M c₀ ctop : ℝ) :=
  Real.sqrt ((4:ℝ)^(4+m)) * (cost m c₀ ctop * Velocity.factor M ^ (4+m))

def constant (m : ℕ) (M c₀ ctop : ℝ) := frameCost m M c₀ ctop * 16^(m+2)

theorem frameCost_pos (m : ℕ) (M c₀ ctop : ℝ) : 0 < frameCost m M c₀ ctop :=
  mul_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos (cost_pos _ _ _) (pow_pos (Velocity.factor_pos M) _))

theorem constant_pos (m : ℕ) (M c₀ ctop : ℝ) : 0 < constant m M c₀ ctop :=
  mul_pos (frameCost_pos m M c₀ ctop) (by positivity)

theorem convert (m : ℕ) (B : ℝ) (j : ℕ) (e : ℝ) :
    B * (radius j ^ (-(1/2:ℝ)) * e) / lengthScale (radius j)^(m+2) =
      (B * 16^(m+2)) * radius j ^ (-(m:ℝ) - 5/2) * e := by
  have hr := radius_pos j
  rw [show -(m:ℝ) - 5/2 = -((m+2:ℕ):ℝ) + -(1/2:ℝ) by push_cast; ring,
    Real.rpow_add hr,Real.rpow_neg hr.le ((m+2:ℕ):ℝ),Real.rpow_natCast,lengthScale,div_pow]
  field_simp

variable (d : Comparison p η f j c τ M C)
    (hs : C 0 * f.amplitude j ≤ 1/8) (hz : z ∈ source f j)
    (A : NormalExtension f.S univ f.n f.g) (ha : placement (radius j) c z ∈ A.V)
include d hs hz ha

theorem component (m : ℕ) (w : Fin (4+m) → Fin 4) :
    let x := placement (radius j) c z
    |Chart.curvatureJet (ambient A.N A.G) m x (f.observerFrame x ∘ w)| ≤
      cost m (C 0) (C (m+2)) * Velocity.factor M ^ (4+m) *
        f.amplitude j / lengthScale (radius j)^(m+2) := by
  intro x
  unfold x
  have hl := pow_pos (scale_pos (radius_pos j)) (m+2)
  rw [le_div_iff₀ hl,← abs_of_pos hl,← abs_mul,pullback d hz A ha,← Real.norm_eq_abs]
  refine ((Chart.curvatureJet (metric d.G) m (d.F z)).le_opNorm _).trans ?_
  have hw := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun i _ => push_frame d hs hz (w i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hw
  exact (mul_le_mul (bound d hs (d.map.maps hz) m) hw (by positivity)
    (mul_nonneg (cost_pos ..).le (d.input.amplitude_nonneg _))).trans_eq (by ring)

theorem observer (m : ℕ) :
    let x := placement (radius j) c z
    f.observerLength x (Chart.curvatureJet (ambient A.N A.G) m x) ≤
      frameCost m M (C 0) (C (m+2)) * f.amplitude j / lengthScale (radius j)^(m+2) := by
  intro x
  let b := cost m (C 0) (C (m+2)) * Velocity.factor M ^ (4+m) *
    f.amplitude j / lengthScale (radius j)^(m+2)
  have he : frameCost m M (C 0) (C (m+2)) * f.amplitude j / lengthScale (radius j)^(m+2) =
      Real.sqrt ((4:ℝ)^(4+m)) * b := by unfold frameCost b; ring
  have hb : 0 ≤ b := by
    have := cost_pos m (C 0) (C (m+2))
    have := Velocity.factor_pos M
    have := d.input.amplitude_nonneg j
    have := scale_pos (radius_pos j)
    unfold b
    positivity
  rw [he,Fields.observerLength,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
  refine ⟨by positivity,le_trans (b := ∑ _w : Fin (4+m) → Fin 4, b^2) ?_ ?_⟩
  · exact Finset.sum_le_sum fun w _ =>
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (component d hs hz A ha m w) 2)
  · simp

omit hz ha in
/-- Uniform in the time and in the choice of ambient representative.
A representative exists at every physical point by the input geometry. -/
theorem estimate (m : ℕ) (ht : t ∈ Icc 0 f.S) (A : NormalExtension f.S univ f.n f.g)
    (hA : point t c ∈ A.V) :
    f.observerLength (point t c) (Chart.curvatureJet (ambient A.N A.G) m (point t c)) ≤
      constant m M (C 0) (C (m+2)) * radius j ^ (-(m:ℝ) - 5/2) * f.e j := by
  have h : point (centreTime j t) 0 ∈ source f j :=
    Einstein.BottomConstraints.mem_domain.mpr ⟨centre_time j ht,mem_ball_self (by norm_num)⟩
  have h' := observer d hs h A (by rwa [centre_placement]) m
  dsimp only at h'
  rw [centre_placement,Fields.amplitude,convert] at h'
  exact h'

end Curvature.Exterior.CurvatureModel
