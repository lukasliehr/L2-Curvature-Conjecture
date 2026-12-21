import Curvature.Parabolic.SmoothGraph.Spatial.Line

/-!
# The translated primitive and its frequency classes

The one extra time-path parameter plays no role in the multiplier.
At each point of the open parameter set and each time, every
coordinate derivative of displacement has the same symbol as
the classical derivative of the continuous representative.
-/

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace Real ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.SmoothGraph.Spatial
open Sobolev (Domain Hs axis weight Complexified)
local notation "X" => Domain 2

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {U V : E × X → C(Icc 0 T,H 4)} {p : E × X}

open Mixed (unitIndex)

def firstSymbol (i : Fin 2) (ξ : X) : ℂ := 2 * π * Complex.I * (ξ i : ℂ)

theorem symbol_sum (ξ : X) :
    (1:ℂ) - firstSymbol 0 ξ ^ 2 - firstSymbol 1 ξ ^ 2 = (lambda ξ : ℂ) := by
  rw [lambda,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp only [firstSymbol,mul_pow,Complex.I_sq]
  push_cast
  ring

theorem Orbit.frequency_dh (hu : Orbit Λ U) (ho : IsOpen Λ) (i : Fin 2)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) :
    (dh i U p t).val.frequency =ᵐ[volume] fun ξ => firstSymbol i ξ • (U p t).val.frequency ξ := by
  have he := realLower_frequency (by norm_num : (2:ℝ) ≤ 4) (dh i U p t)
  rw [hu.lower_dh ho i hp,Translation.derivative] at he
  refine he.symm.trans ((realPartialOf_frequency (s := 2) (unitIndex i) (by norm_num [unitIndex]) (U p t)).trans
    (.of_forall fun ξ => ?_))
  rw [Hs.derivativeFrequency,← Sobolev.symbol_coordinates,axis_directions]
  simp only [firstSymbol,Sobolev.symbol,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,axis,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul]

private theorem frequency_sub (f g : H 4) :
    (f-g).val.frequency =ᵐ[volume] f.val.frequency - g.val.frequency := by
  have he := Hs.frequency_add (f-g).val g.val
  rw [show (f-g).val + g.val = f.val from congrArg Subtype.val (sub_add_cancel f g)] at he
  filter_upwards [he] with ξ h
  exact eq_sub_iff_add_eq.mpr h.symm

def step (U : E × X → C(Icc 0 T,H 4)) :=
  U - dh 0 (dh 0 U) - dh 1 (dh 1 U)

theorem Orbit.step_orbit (hu : Orbit Λ U) (ho : IsOpen Λ) : Orbit Λ (step U) :=
  (hu.sub ((hu.differentiate ho 0).differentiate ho 0)).sub
    ((hu.differentiate ho 1).differentiate ho 1)

theorem Orbit.frequency_step (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) :
    (step U p t).val.frequency =ᵐ[volume] fun ξ => (lambda ξ : ℂ) • (U p t).val.frequency ξ := by
  change (U p t - dh 0 (dh 0 U) p t - dh 1 (dh 1 U) p t).val.frequency =ᵐ[volume] _
  filter_upwards [frequency_sub (U p t - dh 0 (dh 0 U) p t) (dh 1 (dh 1 U) p t),
    frequency_sub (U p t) (dh 0 (dh 0 U) p t),hu.frequency_dh ho 0 hp t,
    hu.frequency_dh ho 1 hp t,(hu.differentiate ho 0).frequency_dh ho 0 hp t,
    (hu.differentiate ho 1).frequency_dh ho 1 hp t] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply,h₅,h₆,h₃,h₄,← symbol_sum,sub_smul,sub_smul,
    one_smul,sq,sq,mul_smul,mul_smul]

def W (U : E × X → C(Icc 0 T,H 4)) : ℕ → E × X → C(Icc 0 T,H 4)
  | 0 => U
  | m+1 => step (W U m)

theorem Orbit.orbit_W (hu : Orbit Λ U) (ho : IsOpen Λ) (m : ℕ) : Orbit Λ (W U m) := by
  induction m with
  | zero => exact hu
  | succ _ ih => exact ih.step_orbit ho

theorem Orbit.frequency_W (hu : Orbit Λ U) (ho : IsOpen Λ) (m : ℕ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) :
    (W U m p t).val.frequency =ᵐ[volume] fun ξ =>
      (lambda ξ : ℂ)^m • (U p t).val.frequency ξ := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    refine ((hu.orbit_W ho m).frequency_step ho hp t).trans ?_
    filter_upwards [ih] with ξ hξ
    rw [hξ,pow_succ',mul_smul]

end Curvature.Parabolic.SmoothGraph.Spatial
