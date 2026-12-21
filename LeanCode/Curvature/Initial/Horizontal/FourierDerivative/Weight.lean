import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Sobolev.Gradient

/-!
# Recovering order three halves in Fourier space

Only the two components of the half-order gradient and the
unweighted scalar are used. The constant two comes from a
scalar inequality applied before integration.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.Horizontal.FourierDerivative

open Parabolic.Graph (Plane)
open Sobolev (L2Class Hs axis weight weight_pos l2_sq_integrable l2_norm_sq)
open ForcedStrip.Norms (Horizontal)
set_option backward.isDefEq.respectTransparency false

def symbolValue (ξ : Plane) (z : ℂ) (i : Fin 2) : ℂ :=
  (2 * π * Complex.I) • (ξ i • z)

theorem weight_bound (ξ : Plane) (z : ℂ) :
    ‖weight ξ ^ (3/2:ℝ) • z‖ ^ 2 ≤ ‖z‖^2 +
      2 * ∑ i, ‖weight ξ ^ (1/2:ℝ) • symbolValue ξ z i‖^2 := by
  have ha := Sobolev.one_le_weight ξ
  have hb := weight_pos ξ
  have he := Sobolev.first_order_weight_sq ξ z
  rw [norm_smul,Real.norm_of_nonneg hb.le,mul_pow] at he
  have hp (s : ℝ) (w : ℂ) :
      ‖weight ξ ^ s • w‖^2 = weight ξ ^ (s*2) * ‖w‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos hb _).le,mul_pow,← Real.rpow_two,
      ← Real.rpow_mul hb.le]
  simp only [symbolValue,hp,← Finset.mul_sum,show (1:ℝ)/2*2 = 1 by norm_num,
    show (3:ℝ)/2*2 = 3 by norm_num,Real.rpow_one]
  rw [show weight ξ ^ (3:ℝ) = weight ξ ^ (3:ℕ) by norm_cast]
  have hh : 0 ≤ (weight ξ - 1) * (weight ξ^2 + weight ξ - 1) * ‖z‖^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (by nlinarith)) (sq_nonneg _)
  nlinarith only [hh,congrArg (fun t : ℝ => weight ξ * t) he]

variable {f : L2Class 2 ℂ} {g : Fin 2 → Horizontal (1/2)}

def component (f : L2Class 2 ℂ) (g : Fin 2 → Horizontal (1/2)) : Prop :=
  ∀ i, (g i).frequency =ᵐ[volume] fun ξ => symbolValue ξ ((𝓕 f : L2Class 2 ℂ) ξ) i

def weighted (f : L2Class 2 ℂ) (ξ : Plane) : ℂ :=
  weight ξ ^ (3/2:ℝ) • (𝓕 f : L2Class 2 ℂ) ξ

def majorant (f : L2Class 2 ℂ) (g : Fin 2 → Horizontal (1/2)) (ξ : Plane) :=
  ‖(𝓕 f : L2Class 2 ℂ) ξ‖^2 + 2 * ∑ i, ‖(g i).stored ξ‖^2

theorem majorant_ae (h : component f g) :
    ∀ᵐ ξ ∂volume, ‖weighted f ξ‖^2 ≤ majorant f g ξ := by
  filter_upwards [ae_all_iff.mpr h] with ξ hx
  refine (weight_bound ξ _).trans_eq ?_
  unfold majorant
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [← hx i,Hs.recover]

theorem recovery (h : component f g) :
    ∃ u : Horizontal (3/2), Hs.physical (by norm_num) u = f ∧
      ‖u‖^2 ≤ ‖f‖^2 + 2 * ∑ i, ‖g i‖^2 := by
  have hi (i : Fin 2) (_ : i ∈ Finset.univ) := l2_sq_integrable (g i).stored
  have hm : Integrable (majorant f g) :=
    (l2_sq_integrable (𝓕 f : L2Class 2 ℂ)).add ((integrable_finsetSum _ hi).const_mul 2)
  have hc : AEStronglyMeasurable (weighted f) volume :=
    Sobolev.weighted_measurable _ (Lp.aestronglyMeasurable _)
  have hi' : Integrable (fun ξ => ‖weighted f ξ‖^2) := by
    refine hm.mono' (hc.norm.pow 2) ?_
    filter_upwards [majorant_ae h] with ξ he
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he
  have hw := (memLp_two_iff_integrable_sq_norm hc).mpr hi'
  let u : Horizontal (3/2) := ⟨hw.toLp _⟩
  have he : u.frequency =ᵐ[volume] (𝓕 f : L2Class 2 ℂ) := by
    filter_upwards [hw.coeFn_toLp] with ξ hx
    apply smul_right_injective ℂ (Real.rpow_pos_of_pos (weight_pos ξ) (3/2:ℝ)).ne'
    dsimp only
    rw [u.recover]
    exact hx
  refine ⟨u,(Lp.fourierTransformₗᵢ Plane ℂ).injective
    (Lp.ext ((Hs.fourier_physical _ u).trans he)),?_⟩
  change ‖u.stored‖^2 ≤ ‖f‖^2 + 2 * ∑ i, ‖(g i).stored‖^2
  rw [l2_norm_sq]
  have hu : ∀ᵐ ξ ∂volume, ‖u.stored ξ‖^2 = ‖weighted f ξ‖^2 :=
    hw.coeFn_toLp.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx
  rw [integral_congr_ae hu]
  refine (integral_mono_ae hi' hm (majorant_ae h)).trans_eq ?_
  unfold majorant
  rw [integral_add (l2_sq_integrable _) ((integrable_finsetSum _ hi).const_mul 2),
    integral_const_mul,integral_finsetSum _ hi]
  simp_rw [← l2_norm_sq,Lp.norm_fourier_eq]

end Curvature.Initial.Horizontal.FourierDerivative
