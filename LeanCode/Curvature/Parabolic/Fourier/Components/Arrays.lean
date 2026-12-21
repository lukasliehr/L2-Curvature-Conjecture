import Curvature.Parabolic.Fourier.Components.Map

/-!
# Scalar coordinates of a real Sobolev array

Projecting every real and imaginary component independently
preserves the full sum of squared norms at every real order.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {s : ℝ} {d : ℕ} {ι : Type*} [Fintype ι]
local notation "Arr" => EuclideanSpace ℝ ι


def disassemble (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι] :
    Hs.realSpace s d (EuclideanSpace ℝ ι) →L[ℝ] (ι → Hs.realSpace s d ℝ) :=
  ContinuousLinearMap.pi fun i => map s d (EuclideanSpace.proj i)

theorem disassemble_frequency (u : Hs.realSpace s d Arr) (i : ι) :
    (disassemble s d ι u i).val.frequency =ᵐ[volume]
      fun ξ => Components.lift (EuclideanSpace.proj i) (u.val.frequency ξ) :=
  map_frequency _ _

theorem disassemble_value (hs : (d:ℝ)/2 < s) (ι : Type*) [Fintype ι]
    (u : Hs.realSpace s d (EuclideanSpace ℝ ι)) (x : Domain d) (i : ι) :
    Hs.realRepresentative (disassemble s d ι u i) x =
        Hs.realRepresentative u x i :=
  map_value hs (EuclideanSpace.proj i) u x

theorem lift_coordinates (z : Complexified Arr) :
    ‖z‖^2 = ∑ i : ι, ‖Components.lift (EuclideanSpace.proj i) z‖^2 := by
  rw [← Complexified.ofPair_decomposition z]
  simp only [Components.lift_pair,Complexified.norm_ofPair_sq,Finset.sum_add_distrib]
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  rfl

theorem disassemble_norm_sq (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι]
    (u : Hs.realSpace s d (EuclideanSpace ℝ ι)) :
    ‖u‖^2 = ∑ i, ‖disassemble s d ι u i‖^2 := by
  change ‖u.val‖^2 = ∑ i, ‖(disassemble s d ι u i).val‖^2
  simp_rw [Hs.norm_sq_eq_integral]
  rw [← integral_finsetSum _ (fun i _ =>
    Hs.integrable_weighted_sq (disassemble s d ι u i).val)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (disassemble_frequency u)] with ξ hξ
  simp only [hξ,← Finset.mul_sum,lift_coordinates (u.val.frequency ξ)]

theorem disassemble_injective (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι] :
    Function.Injective (disassemble s d ι) := by
  intro u v h
  have he := disassemble_norm_sq s d ι (u-v)
  rw [map_sub,h,sub_self] at he
  simpa [sub_eq_zero] using he

open scoped Classical in
def slot (i : ι) : ℝ →L[ℝ] Arr :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

open scoped Classical in
theorem slot_apply (i j : ι) (x : ℝ) : slot i x j = if i = j then x else 0 := by
  simp [slot,eq_comm]

open scoped Classical in
theorem slot_lift (i j : ι) (z : Complexified ℝ) :
    Components.lift (EuclideanSpace.proj j) (Components.lift (slot i) z) =
      if i = j then z else 0 := by
  rw [← Complexified.ofPair_decomposition z,Components.lift_pair,Components.lift_pair]
  by_cases h : i = j
  · simp [slot_apply,h]
  · simp [slot_apply,h,Complexified.ofPair]

open scoped Classical in
theorem slot_disassemble (i j : ι) (u : Hs.realSpace s d ℝ) :
    disassemble s d ι (map s d (slot i) u) j = if i = j then u else 0 := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (disassemble_frequency (map s d (slot i) u) j).trans ?_
  by_cases h : i = j
  · filter_upwards [map_frequency (slot i) u] with ξ hξ
    rw [hξ,slot_lift,if_pos h,if_pos h]
  · filter_upwards [map_frequency (slot i) u,
      Lp.coeFn_zero (Complexified ℝ) 2 (volume : Measure (Domain d))] with ξ hξ hz
    rw [hξ,slot_lift,if_neg h,if_neg h]
    change 0 = weight ξ ^ (-s) • (0 : Sobolev.L2Class d (Complexified ℝ)) ξ
    rw [hz,Pi.zero_apply,smul_zero]

end Curvature.Parabolic
