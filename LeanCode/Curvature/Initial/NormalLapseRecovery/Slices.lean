import Curvature.Initial.NormalLapseRecovery.Decay

/-!
# Plane Fourier bounds on every slice of the normal lapse
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseRecovery
open Parabolic.Graph (Field Label Ambient Plane Φ speed)
open Continuity (times box region dV bulk leafSup Na)
open SpatialBounds (DqLength)
open Local (rotate)
open RicciCoordinates (Mat)
open Sobolev (axis Hs)
open ForcedStrip.Norms (Horizontal Represents size finite_iff lower_le size_zero)
open NormalLapseEstimate (Nq)
open LapseBridge (p q β a)
open BranchEnergy (energy top mixed spatial level embed Regular Lift)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sharp.PlaneSobolev (half_range)
open Horizontal.FourierDerivative (part)
open BranchEnergy (Scalar embed_norm lift)

def plane := ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2))

theorem embedding {F : Plane → ℝ} {u : Horizontal (1/2)} (hu : Represents (embed F) u) :
    eLpNorm F 4 volume ≤ plane * size (1/2) (embed F) := by
  rw [← embed_norm,← eLpNorm_congr_ae (PlanarMultipliers.physical half_range.1.le hu),
    hu.size_eq]
  exact Sharp.PlaneSobolev.four _

theorem derivative_size {F : Plane → ℝ} {u : Horizontal 3}
    (hu : Represents (embed F) u) (hs : ContDiff ℝ (∞:ℕ∞ω) F) (i : Fin 2) :
    eLpNorm (spatial i F) 2 volume ≤ size 1 (embed F) := by
  obtain ⟨z,hz,hb⟩ := BranchProducts.derivative_at i hu (BranchEnergy.smooth_embed hs)
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ)-1 = 0)
  rw [← embed_norm,← BranchEnergy.part_embed i hs,← size_zero
    (BranchProducts.part_smooth i (BranchEnergy.smooth_embed hs)).continuous.aestronglyMeasurable,
    hz.size_eq,(hu.lower (by norm_num : (1:ℝ) ≤ 3)).size_eq]
  exact enorm_le_iff_norm_le.mpr hb

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "U'" => Function.curry (Nq c' g' f' dt')

theorem finite : energy b (p H) (q H) < ⊤ := by
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  exact (hP.energy_le H.measures.span (jet H)).trans_lt ENNReal.ofReal_lt_top

theorem top_bound (s : ℝ) (hs : s ∈ times b) :
    size (1/2) (embed (p H s)) ≤ top b (1/2) (p H) := by
  unfold top
  exact le_iSup₂_of_le s hs le_rfl

theorem two_leaf (s : ℝ) (hs : s ∈ times b) :
    eLpNorm (p H s) 2 volume ≤ top b (1/2) (p H) := by
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  rw [← embed_norm,← size_zero (BranchEnergy.smooth_embed (hP.smooth s hs)).continuous.aestronglyMeasurable]
  exact (lower_le (by norm_num : (0:ℝ) ≤ 1/2) _).trans (top_bound H s hs)

theorem four_leaf (s : ℝ) (hs : s ∈ times b) :
    eLpNorm (p H s) 4 volume ≤ plane * top b (1/2) (p H) := by
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  exact (embedding ((hP.represents s hs).lower (by norm_num : (1:ℝ)/2 ≤ 3))).trans
    (mul_le_mul_right (top_bound H s hs) plane)

theorem p_part (s : ℝ) (hs : s ∈ times b) (i : Fin 2) :
    eLpNorm (spatial i (p H s)) 2 volume ≤ level 1 (p H) s := by
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  exact derivative_size (hP.represents s hs) (hP.smooth s hs) i

theorem M₂ : leafSup b g' f' 2 (Na c' g' f' dt') ≤ 8 * top b (1/2) (p H) := by
  refine iSup₂_le fun s hs => ?_
  rw [← funext (LapseBridge.p_eq H hs)]
  exact (FirstOrder.leaf_upper H.measures hs (by norm_num) _).trans (mul_le_mul_right (two_leaf H s hs) _)

theorem M₄ : leafSup b g' f' 4 (Na c' g' f' dt') ≤ 8 * (plane * top b (1/2) (p H)) := by
  refine iSup₂_le fun s hs => ?_
  rw [← funext (LapseBridge.p_eq H hs)]
  exact (FirstOrder.leaf_upper H.measures hs (by norm_num) _).trans (mul_le_mul_right (four_leaf H s hs) _)

end Curvature.Initial.NormalLapseRecovery
