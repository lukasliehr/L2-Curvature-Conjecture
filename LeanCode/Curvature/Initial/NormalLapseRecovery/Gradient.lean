import Curvature.Initial.NormalLapseRecovery.Slices
import Curvature.Initial.LapseRecovery.Continuity

/-!
# Recovering the bulk tangent gradient

Use the planar estimate at order one, then the pullback of
metric volume on the whole closed prefix.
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
open FirstOrder (product stripVolume)
open Sobolev (L2Class)

theorem product_norm {b : ℝ} {F : Label → ℝ} (hc : ContinuousOn F (box b)) :
    eLpNorm F 2 (product b) =
      eLpNorm (fun t => eLpNorm (fun y => F (t,y)) 2 volume) 2 (measure b) := by
  have he (f : ℝ → ℝ≥0∞) : eLpNorm f 2 (measure b) ^ 2 = ∫⁻ s, f s ^ 2 ∂measure b := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := measure b) (p := 2) two_ne_zero
  have hh := Incoming.product_power hc (by decide : 1 ≤ 2)
  norm_num only [Nat.cast_ofNat] at hh
  have hi := hh.trans (he _).symm
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp hi.le)
    ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp hi.ge)

theorem bulk_le {b : ℝ} {g : Field} {f dt F : Label → ℝ}
    (m : GraphMeasures.Data b g f dt) (P : Continuity.Prefix b f dt) (hc : ContinuousOn F (box b)) :
    bulk b g f 2 F ≤ 8 * eLpNorm F 2 (product b) := by
  let G := F ∘ Parabolic.Graph.labels (times b) f
  have hh : ContinuousOn G (region b f) :=
    hc.comp P.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)
  refine (FirstOrder.product_upper m hh (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_eq ?_
  refine congrArg (8 * ·) (eLpNorm_congr_ae ?_)
  exact (ae_restrict_mem (GraphMeasures.measurable_box b)).mono
    fun w hw => congrArg F (P.inverse hw)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "U'" => Function.curry (Nq c' g' f' dt')

theorem Dq_slice (s : ℝ) (hs : s ∈ times b) :
    eLpNorm (fun y => DqLength c' g' f' dt' (s,y)) 2 volume ≤
      4 * level 1 (p H) s := by
  let d := fun (i : Fin 2) (y : Plane) => ‖spatial i (p H s) y‖
  have hp := LapseBridge.slice_smooth H (LapseBridge.smooth_p H) (LapseBridge.before H hs)
  have hc (i : Fin 2) : Continuous (d i) :=
    (BranchEnergy.smooth_spatial i hp).continuous.norm
  have hd (i : Fin 2) : eLpNorm (d i) 2 volume ≤ level 1 (p H) s := by
    rw [show d i = (fun y => ‖spatial i (p H s) y‖) from rfl,eLpNorm_norm]
    exact p_part H s hs i
  have he (y) : ‖DqLength c' g' f' dt' (s,y)‖ ≤ 2 * ‖(d 0 + d 1) y‖ := by
    have hh := LapseCoefficients.Dq_le H hs y
    rw [Real.norm_of_nonneg (show 0 ≤ DqLength c' g' f' dt' (s,y) from Real.sqrt_nonneg _),
      Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [Fin.sum_univ_two] at hh
    exact hh
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) _).trans ?_
  have hi := (eLpNorm_add_le ((hc 0).aestronglyMeasurable (μ := volume))
    (hc 1).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (hd 0) (hd 1))
  rw [ENNReal.ofReal_ofNat]
  exact (mul_le_mul_right hi _).trans_eq (by ring)

theorem Dq_bound :
    bulk b g' f' 2 (DqLength c' g' f' dt') ≤ 32 * mixed b 1 (p H) := by
  have hc := LapseRecovery.Dq_continuous (LapseBridge.chart H) H.prefix
  refine (bulk_le H.measures H.prefix hc).trans ?_
  rw [product_norm hc]
  obtain ⟨P,hP⟩ := LapseBridge.regular_p H
  have hi := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := measure b) (c := 4)
    (f := fun t => eLpNorm (fun y => DqLength c' g' f' dt' (t,y)) 2 volume)
    (g := level 1 (p H)) 2
    (hP.measurable (by norm_num : (1:ℝ) ≤ 3)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => Dq_slice H s hs)
  exact (mul_le_mul_right hi 8).trans_eq (by unfold mixed; ring)

end Curvature.Initial.NormalLapseRecovery
