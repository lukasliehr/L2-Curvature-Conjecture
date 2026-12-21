import Curvature.Fourier.Normalization.Weak
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The angular-frequency gradient norm

For Lemma 63.1 (`st:fm085-1:fourier`), square and sum the exact
coordinate formulas. Both directions use the same physical H¹ class
and do not require integrability of the original representative.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing axis HasWeakDeriv HasWeakGradient Gradient Hs weight
  weak_gradient_components l2_sq_integrable l2_norm_sq weak_coordinate_fourier)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : ℕ}

private theorem radial_sum (f : L2Class d E) {G : Fin d → L2Class d E}
    (hG : ∀ j, HasWeakDeriv volume ⊤ [axis j] f (G j)) :
    (fun ξ => ‖ξ‖^2 * ‖frequency f ξ‖^2) =ᵐ[volume]
      fun ξ => ∑ j, ‖frequency (G j) ξ‖^2 := by
  filter_upwards [ae_all_iff.mpr (fun j => frequency_partial j (hG j))] with ξ hξ
  simp only [hξ,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,mul_pow,
    EuclideanSpace.real_norm_sq_eq,Finset.sum_mul,Real.norm_eq_abs,sq_abs]

theorem radial_iff_partials (f : L2Class d E) :
    MemLp (fun ξ => ‖ξ‖ • frequency f ξ) 2 ↔
      ∀ j, ∃ g : L2Class d E, HasWeakDeriv volume ⊤ [axis j] f g := by
  constructor
  · intro hm j
    apply (exists_partial_iff j f).mpr
    have hc : Continuous (fun ξ : Domain d => Complex.I * (ξ j : ℂ)) := by fun_prop
    refine hm.mono (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
    refine .of_forall fun ξ => ?_
    simp only [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_norm]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ξ j) (norm_nonneg _)
  · intro h
    choose G hG using h
    have ha : AEStronglyMeasurable (fun ξ => ‖ξ‖ • frequency f ξ) volume :=
      continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (frequency f))
    refine (memLp_two_iff_integrable_sq_norm ha).mpr ?_
    have he := radial_sum f hG
    simp only [norm_smul,norm_norm,mul_pow]
    exact (integrable_finsetSum _ (fun j _ => l2_sq_integrable (frequency (G j)))).congr he.symm

theorem radial_iff_one (f : L2Class d E) :
    MemLp (fun ξ => ‖ξ‖ • frequency f ξ) 2 ↔ f ∈ Set.range (Hs.physical zero_le_one) := by
  rw [radial_iff_partials]
  constructor
  · intro h
    choose G hG using h
    rw [Hs.mem_range_physical_iff]
    simp only [Real.rpow_one]
    have ha : AEStronglyMeasurable (fun ξ => weight ξ • (𝓕 f : L2Class d E) ξ) volume :=
      Sobolev.continuous_weight.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 f : L2Class d E))
    refine (memLp_two_iff_integrable_sq_norm ha).mpr ?_
    refine ((l2_sq_integrable (𝓕 f : L2Class d E)).add (integrable_finsetSum Finset.univ
      (fun j _ => l2_sq_integrable (𝓕 (G j) : L2Class d E)))).congr ?_
    have hs (j) := (weak_coordinate_fourier j f (G j)).mp (hG j)
    filter_upwards [ae_all_iff.mpr hs] with ξ hξ
    simp only [Pi.add_apply,Sobolev.first_order_weight_sq,hξ]
  · rintro ⟨u,rfl⟩
    obtain ⟨g,hg⟩ := Hs.exists_gradient u
    obtain ⟨G,hG,_⟩ := weak_gradient_components hg
    exact fun j => ⟨G j,hG j⟩

theorem inverse_one (f : L2Class d E) :
    frequency.symm f ∈ Set.range (Hs.physical zero_le_one) ↔ MemLp (fun ξ => ‖ξ‖ • f ξ) 2 := by
  rw [← radial_iff_one,LinearIsometryEquiv.apply_symm_apply]

variable {f : L2Class d E} {G : L2Class d (Gradient d E)}

theorem gradient_sq (hG : HasWeakGradient ⊤ f G) :
    ‖G‖^2 = ∫ ξ, ‖ξ‖^2 * ‖frequency f ξ‖^2 := by
  obtain ⟨g,hg,he⟩ := weak_gradient_components hG
  rw [he,integral_congr_ae (radial_sum f hg),integral_finsetSum _
    (fun j _ => l2_sq_integrable (frequency (g j)))]
  exact Finset.sum_congr rfl fun j _ => by rw [← l2_norm_sq,LinearIsometryEquiv.norm_map]

theorem gradient_norm (hG : HasWeakGradient ⊤ f G) :
    ‖G‖ = lpNorm (fun ξ => ‖ξ‖ • frequency f ξ) 2 volume := by
  obtain ⟨g,hg,_⟩ := weak_gradient_components hG
  have hm := (radial_iff_partials f).mpr (fun j => ⟨g j,hg j⟩)
  have he : ‖hm.toLp _‖ = lpNorm (fun ξ => ‖ξ‖ • frequency f ξ) 2 volume :=
    (Lp.norm_toLp _ hm).trans (toReal_eLpNorm hm.1)
  rw [← he]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradient_sq hG,l2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with ξ hξ
  simp only [hξ,norm_smul,norm_norm,mul_pow]

end Curvature.Fourier.Normalization
