import Curvature.FIO.Homogeneous.Onto
import Curvature.Fourier.Normalization.Gradient

/-!
# The ordered weak Hessian in the homogeneous realization

Lemma `sc:fio:homogeneous-target`, part 3. The Fourier square
sum holds before any radial integrability is known. Nonnegativity
then transfers integrability in each direction without subtracting
any infinite quantities.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.FIO.Homogeneous
open Sobolev (L2Class axis l2_norm_sq l2_sq_integrable Hs HasWeakDeriv testD)
open Fourier.Normalization (frequency_partial radial_iff_partials radial_iff_one)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def Partials (f : Scalar) (g : Fin 3 → Scalar) :=
  ∀ j, HasWeakDeriv volume ⊤ [axis j] f (g j)

def Hessian (v : Dot) (h : Fin 3 → Fin 3 → Scalar) :=
  ∀ j k, HasWeakDeriv volume ⊤ [axis j,axis k] v.value (h j k)

def density (f : Scalar) (ξ : X) := ‖‖ξ‖ • frequency f ξ‖^2

theorem integrable_iff (f : Scalar) :
    Integrable (density f) ↔ MemLp (fun ξ => ‖ξ‖ • frequency f ξ) 2 :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (frequency f)))).symm

theorem integrable_iff_one (f : Scalar) :
    Integrable (density f) ↔ f ∈ Set.range (Hs.physical (d := 3) (E := ℂ) zero_le_one) :=
  (integrable_iff f).trans (radial_iff_one f)

theorem integrable_iff_partials (f : Scalar) :
    Integrable (density f) ↔ ∃ g, Partials f g := by
  rw [integrable_iff,radial_iff_partials]
  exact ⟨fun h => by choose g hg using h; exact ⟨g,hg⟩,
    fun ⟨g,hg⟩ j => ⟨g j,hg j⟩⟩

theorem partials_norm {f : Scalar} {g : Fin 3 → Scalar} (hg : Partials f g) :
    (∫ ξ, density f ξ) = ∑ j, ‖g j‖^2 := by
  have he : density f =ᵐ[volume] fun ξ => ∑ j, ‖frequency (g j) ξ‖^2 := by
    filter_upwards [ae_all_iff.mpr (fun j => frequency_partial j (hg j))] with ξ h
    simp only [density,h,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      norm_norm,mul_pow,← Finset.sum_mul,← PiLp.norm_sq_eq_of_L2]
  rw [integral_congr_ae he,integral_finsetSum _ (fun j _ => l2_sq_integrable (frequency (g j)))]
  exact Finset.sum_congr rfl fun j _ => by rw [← l2_norm_sq,LinearIsometryEquiv.norm_map]

theorem hessian_entry_iff (v : Dot) (j k : Fin 3) (u : Scalar) :
    HasWeakDeriv volume ⊤ [axis j,axis k] v.value u ↔
      HasWeakDeriv volume ⊤ [axis k] (component j v) u := by
  have h := component_weak j v
  refine ⟨fun he => ⟨h.target,he.target,?_⟩,fun hk => h.append hk⟩
  intro φ
  rw [he.equation φ,h.equation (testD [axis k] φ),← Sobolev.testD_append]
  norm_num

theorem hessian_iff (v : Dot) (h : Fin 3 → Fin 3 → Scalar) :
    Hessian v h ↔ ∀ j, Partials (component j v) (h j) :=
  forall_congr' fun j => forall_congr' fun k => hessian_entry_iff v j k (h j k)

theorem density_sum (v : Dot) :
    density (absolute v) =ᵐ[volume] fun ξ => ∑ j, density (component j v) ξ := by
  filter_upwards [(related v).pointwise] with ξ h
  change _ = ‖frequency (absolute v) ξ‖^2 at h
  simp only [density,norm_smul,norm_norm,mul_pow,← Finset.mul_sum,h]

theorem integrable_sum (v : Dot) :
    Integrable (density (absolute v)) ↔ ∀ j, Integrable (density (component j v)) := by
  refine ⟨fun h j => ?_,fun h => (integrable_finsetSum _ (fun j _ => h j)).congr (density_sum v).symm⟩
  have hm : AEStronglyMeasurable (density (component j v)) volume :=
    (continuous_norm.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (frequency (component j v)))).norm.pow 2
  refine h.mono' hm ?_
  filter_upwards [density_sum v] with ξ hξ
  rw [hξ,Real.norm_of_nonneg (show 0 ≤ density (component j v) ξ from sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => density (component i v) ξ)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem second_iff (v : Dot) :
    absolute v ∈ Set.range (Hs.physical (d := 3) (E := ℂ) zero_le_one) ↔
      ∃ h, Hessian v h := by
  rw [← integrable_iff_one,integrable_sum]
  simp_rw [integrable_iff_partials,hessian_iff]
  constructor
  · intro he
    choose h hh using he
    exact ⟨h,hh⟩
  · exact fun ⟨h,hh⟩ j => ⟨h j,hh j⟩

theorem second_norm {v : Dot} {g : Fin 3 → Scalar} {h : Fin 3 → Fin 3 → Scalar}
    (hg : Partials (absolute v) g) (hh : Hessian v h) :
    (∑ k, ‖g k‖^2) = ∑ j, ∑ k, ‖h j k‖^2 := by
  have hp := (hessian_iff v h).mp hh
  have hi (j : Fin 3) (_ : j ∈ Finset.univ) : Integrable (density (component j v)) :=
    (integrable_iff_partials _).mpr ⟨h j,hp j⟩
  rw [← partials_norm hg,integral_congr_ae (density_sum v),integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => partials_norm (hp j)

end Curvature.FIO.Homogeneous
