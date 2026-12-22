import Curvature.Initial.NormalLapseRecovery.Slices

/-!
# Negative half-order control of the second normal derivative

The time derivative is estimated in the weak Fourier norm.
The drift term uses only the zeroth order multiplier bound
and the spatial H¹ norm of the solution.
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

open PlanarHeat (measure)
open BranchEnergy (lift embed_norm smooth_embed)
open ForcedStrip.Norms (represents_L2)

def M (C : ℝ) := ENNReal.ofReal (factor C)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "U'" => Function.curry (Nq c' g' f' dt')

variable (hs : d^2 * ε ≤ 1)
include hs

theorem drift_bound (s : ℝ) (ht : s ∈ times b) :
    eLpNorm (drift H s) 2 volume ≤ (2 * M C) * level 1 (p H) s := by
  let G := fun i y => β H i s y * spatial i (p H s) y
  have hc (i) : Continuous (G i) := by
    have hu := LapseBridge.before H ht
    exact (LapseBridge.slice_smooth H (LapseBridge.smooth_β H i) hu).continuous.mul
      (BranchEnergy.smooth_spatial i
        (LapseBridge.slice_smooth H (LapseBridge.smooth_p H) hu)).continuous
  have he (i) : eLpNorm (G i) 2 volume ≤ M C * level 1 (p H) s := by
    refine le_trans ?_ (mul_le_mul_right (p_part H s ht i) (M C))
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := factor C)
    exact .of_forall fun y => by
      rw [show G i y = β H i s y * spatial i (p H s) y from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_right (beta_le H hs ht i y) (norm_nonneg _)
  have heq : drift H s = G 0 + G 1 := funext fun _ => Fin.sum_univ_two _
  rw [heq,two_mul,add_mul]
  exact (eLpNorm_add_le (hc 0).aestronglyMeasurable (hc 1).aestronglyMeasurable
    (by norm_num)).trans (add_le_add (he _) (he _))

theorem normal_slice (s : ℝ) (ht : s ∈ times b) :
    level (-1/2) U' s ≤ M C * (level (-1/2) (q H) s + (2*M C) * level 1 (p H) s) := by
  have hD : MemLp (embed (drift H s)) 2 volume := by
    refine ⟨(smooth_embed (smooth_drift H s ht)).continuous.aestronglyMeasurable,?_⟩
    rw [embed_norm]
    exact ((data_drift H).slice_mem [] ht).2
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  have hq := (hP.jet.rate H.measures.span (jet H).lifted ht).lower (by norm_num : (-1:ℝ)/2 ≤ 3)
  have hd := (represents_L2 hD).lower (by norm_num : (-1:ℝ)/2 ≤ 0)
  have hsum := BranchEnergy.rep_add hq hd
  have hinv := inverse H hs ht
  let L := hinv.multiplier (r := -1/2) (by norm_num)
  have hf : lift U' s = IncomingMultipliers.embed (fun y => (a H s y)⁻¹) *
      (lift (q H) s + embed (drift H s)) := by
    funext y
    change (Nq c' g' f' dt' (s,y) : ℂ) = _
    rw [pullback H ht,Complex.ofReal_mul,Complex.ofReal_add]
    rfl
  rw [level,hf]
  refine (L.size_le (smooth_embed hinv.smooth) (finite_iff.mpr ⟨_,hsum⟩)).trans
    (mul_le_mul_right ?_ (M C))
  have hd' : size (-1/2) (embed (drift H s)) ≤ 2*M C * level 1 (p H) s := by
    refine (lower_le (by norm_num : (-1:ℝ)/2 ≤ 0) _).trans ?_
    rw [size_zero hD.1,embed_norm]
    exact drift_bound H hs s ht
  unfold level
  rw [hsum.size_eq,hq.size_eq]
  rw [hd.size_eq] at hd'
  exact (enorm_add_le ..).trans (add_le_add le_rfl hd')

theorem normal_mixed :
    mixed b (-1/2) U' ≤ M C * (mixed b (-1/2) (q H) + 2*M C * mixed b 1 (p H)) := by
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  let Q₀ := level (-1/2) (q H)
  let U₀ := level 1 (p H)
  let V₀ := fun t => (2*M C) * U₀ t
  have hQ : AEMeasurable Q₀ (measure b) :=
    hP.rate_measurable H.measures.span (jet H) (by norm_num)
  have hU : AEMeasurable U₀ (measure b) := hP.measurable (by norm_num)
  have hV : AEMeasurable V₀ (measure b) := aemeasurable_const.mul hU
  have h₁ : eLpNorm V₀ 2 (measure b) ≤ 2*M C * eLpNorm U₀ 2 (measure b) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hU.aestronglyMeasurable
      (.of_forall fun _ => le_rfl)
  have h₂ : eLpNorm (Q₀ + V₀) 2 (measure b) ≤
      eLpNorm Q₀ 2 (measure b) + 2*M C * eLpNorm U₀ 2 (measure b) :=
    (eLpNorm_add_le hQ.aestronglyMeasurable hV.aestronglyMeasurable (by norm_num)).trans
      (add_le_add le_rfl h₁)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (f := level (-1/2) U') (g := Q₀+V₀)
    (c := M C) 2 (hQ.add hV).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s ht => normal_slice H hs s ht)).trans
        (mul_le_mul_right h₂ _)

end Curvature.Initial.NormalLapseRecovery
