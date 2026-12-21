import Curvature.Sharp.Interpolation.Complex
import Curvature.Sobolev.RealInteger

/-!
# Attainment on the real Sobolev endpoint

The real even multiplier preserves reflection-conjugation.
Thus the minimizing section belongs to the actual real
order-one space for every real input array.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs weight weight_pos continuous_weight)
open Curvature.Interpolation (Pair inclusion c c_pos)

variable {r s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

open Sobolev (Complexified embedL2 norm_embedL2 embedL2_ae embedL2_injective)
open Sobolev.Complexified (conjugate)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def realPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Pair ℝ (L2Class 2 E) (L2Class 2 E) (Hs.realSpace 1 2 E) :=
  inclusion (Hs.realPhysical zero_le_one).toLinearMap (Hs.realPhysical_injective zero_le_one)

theorem real_total (f : L2Class 2 E) : f ∈ (realPair E).total :=
  Pair.mem_inclusion _ f

theorem mem_real_iff (hs : 0 ≤ s) (f : L2Class d E) :
    f ∈ Set.range (Hs.realPhysical hs) ↔ embedL2 f ∈ Set.range (Hs.physical hs) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,(Hs.embedL2_realPhysical _ _).symm⟩
  rintro ⟨v,hv⟩
  have hr : v ∈ Hs.realSpace s d E := by
    apply (Hs.mem_realSpace_iff_physical hs v).mpr
    rw [hv]
    filter_upwards [embedL2_ae f] with x hx using ⟨f x,hx.symm⟩
  exact ⟨⟨v,hr⟩,embedL2_injective ((Hs.embedL2_realPhysical _ ⟨v,hr⟩).trans hv)⟩

theorem real_minimizer (hr : 0 < r) (f : L2Class d E) :
    ∃ v : Hs.realSpace 1 d E,
      v.val.frequency =ᵐ[volume] chosen r (𝓕 (embedL2 f) : L2Class d (Complexified E)) := by
  obtain ⟨v,hv⟩ := minimizer hr (embedL2 f)
  obtain ⟨u,hu⟩ := Hs.realPhysical_zero_surjective f
  have he : u.val.frequency =ᵐ[volume] (𝓕 (embedL2 f) : L2Class d (Complexified E)) := by
    rw [← hu,Hs.embedL2_realPhysical]
    exact (Hs.fourier_physical _ _).symm
  have hs := (Hs.mem_realSpace_iff_ae u.val he).mp u.property
  refine ⟨⟨v,(Hs.mem_realSpace_iff_ae v hv).mpr ?_⟩,hv⟩
  filter_upwards [hs] with ξ hξ
  simp only [chosen,Sobolev.weight_neg,map_smul,hξ]

theorem real_cost (r : ℝ) (f : L2Class d E) (v : Hs.realSpace 1 d E) :
    ‖f - Hs.realPhysical zero_le_one v‖^2 + r^2 * ‖v‖^2 =
      ‖embedL2 f - Hs.physical zero_le_one v.val‖^2 + r^2 * ‖v.val‖^2 := by
  rw [← norm_embedL2 (f - _),map_sub,Hs.embedL2_realPhysical]
  rfl

theorem real_K (hr : 0 < r) (f : L2Class 2 E) :
    (realPair E).K r f ^ 2 =
      ∫ ξ, density r (𝓕 (embedL2 f) : L2Class 2 (Complexified E)) ξ := by
  obtain ⟨v,hv⟩ := real_minimizer hr f
  refine Eq.trans ?_ ((real_cost r f v).trans (cost_exact hv))
  refine (realPair E).K_sq_minimum (real_total f) hr ?_ ?_
  · exact sub_add_cancel _ _
  intro x y he
  change x + Hs.realPhysical zero_le_one y = f at he
  rw [show x = _ from eq_sub_of_add_eq he,real_cost,real_cost,cost_exact hv]
  exact cost_lower _ _ _

theorem K_embed (r : ℝ) (f : L2Class 2 E) :
    (realPair E).K r f = (complexPair (Complexified E)).K r (embedL2 f) := by
  by_cases hr : 0 < r
  · apply (sq_eq_sq₀ ((realPair E).K_nonneg _ (real_total f))
      ((complexPair _).K_nonneg _ (complex_total _))).mp
    rw [real_K hr,complex_K hr]
  simp [Pair.K,hr]

end Curvature.Sharp.Interpolation
