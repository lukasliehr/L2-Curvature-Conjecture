import Curvature.Initial.PhysicalVelocity
import Curvature.Initial.SelectedSeed

/-!
# Simultaneous smallness for the physical correction

Keep the extended metric size until finiteness is proved. The
correction constant and the size constant are chosen before the
datum, using the same normalized fields as the selected solution.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
open Inversion (η δ)
open Sobolev (S₃ S₃_pos)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open Extension.Classical (Setup)

variable {c : Extension.Classical.Choices} {A : Setup c} {p₀ : Parameters A}

structure Result (g h : Field) (u : Seed) : Prop where
  finite : δ g h ≠ ⊤
  size : δ g h ≤ 1/128
  eta : η g ≤ 1/2
  small : 9 * ENNReal.ofReal S₃ * δ g h ≤ 1/4
  correction : ∀ σ, AnnularBound (p u σ) (PhysicalVelocity.correction g h u σ) (1/16)

theorem Result.small_real (H : Result g h u) :
    9 * S₃ * (δ g h).toReal ≤ 1/4 := by
  have hh := ENNReal.toReal_mono (by finiteness) H.small
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_ofReal S₃_pos.le,
    ENNReal.toReal_ofNat,ENNReal.toReal_one] using hh

theorem enlarge {f : Inversion.Amplitude}
    (h : AnnularBound u f a) (hab : a ≤ b) : AnnularBound u f b := by
  intro t
  obtain ⟨v,hv,hl,hr⟩ := h t
  exact ⟨v,hv,hl.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _)),
    hr.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

def limit (C K : ℝ) :=
  min (128*K)⁻¹ (min (16*C*K)⁻¹ (36*S₃*K)⁻¹)

theorem limit_pos (hC : 1 ≤ C) (hK : 1 ≤ K) : 0 < limit C K := by
  have h := S₃_pos
  unfold limit
  positivity

theorem budget (hC : 1 ≤ C) (hK : 1 ≤ K) (hε : ε ≤ limit C K)
    (hd : δ g h ≤ ENNReal.ofReal (K*ε)) :
    δ g h ≠ ⊤ ∧ δ g h ≤ 1/128 ∧ η g ≤ 1/2 ∧
      9 * ENNReal.ofReal S₃ * δ g h ≤ 1/4 ∧ C * (δ g h).toReal ≤ 1/16 := by
  have hs := S₃_pos
  obtain ⟨h₁,h₂,h₃⟩ := (show ε ≤ (128*K)⁻¹ ∧ ε ≤ (16*C*K)⁻¹ ∧ ε ≤ (36*S₃*K)⁻¹ by
    simpa only [limit,le_min_iff] using hε)
  rw [← one_div,le_div_iff₀' (by positivity)] at h₁ h₂ h₃
  have hsmall : δ g h ≤ 1/128 := by
    refine hd.trans ((ENNReal.ofReal_le_ofReal (show K*ε ≤ 1/128 by linarith only [h₁])).trans_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  have he := (le_self_add.trans (Inversion.eta_bound g h)).trans hsmall
  refine ⟨(hd.trans_lt ENNReal.ofReal_lt_top).ne,hsmall,he.trans ?_,?_,?_⟩
  · exact ENNReal.div_le_div_left (by norm_num) _
  · refine (mul_le_mul_right hd _).trans ?_
    rw [show (9:ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (show 9*S₃*(K*ε) ≤ 1/4 by linarith only [h₃])).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  · have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
    by_cases hε' : 0 ≤ K*ε
    · rw [ENNReal.toReal_ofReal hε'] at hh
      linarith only [h₂,mul_le_mul_of_nonneg_left hh (zero_le_one.trans hC)]
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hε'),ENNReal.toReal_zero] at hh
    rw [le_antisymm hh ENNReal.toReal_nonneg,mul_zero]
    norm_num

end Curvature.Initial.SelectedPerturbation
