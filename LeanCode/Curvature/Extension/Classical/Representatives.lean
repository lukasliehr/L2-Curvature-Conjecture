import Curvature.Extension.Classical.LinearRaw
import Curvature.Extension.Classical.Free.Weight
import Curvature.Weighted.Products.Pointwise

/-!
# Representatives of the seed and correction

Definition 42.2, `st:classical-extension:coupled`. The metric entries are
taken from their unique continuous representatives. For the actual
seed, the continuous representatives agree everywhere with the free
extensions. The second component is identified as a Lebesgue class.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

@[simp] theorem vol_top : vol ⊤ = volume := by simp [vol]

namespace A

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : A E)

def representative : X → E := (u.mem.1.exists_continuous_two).exists.choose

theorem continuous_representative : Continuous u.representative :=
  u.mem.1.exists_continuous_two.exists.choose_spec.1

theorem representative_ae : u.representative =ᵐ[volume] u.repr :=
  u.mem.1.exists_continuous_two.exists.choose_spec.2

theorem representative_unique {f : X → E} (hf : Continuous f) (he : f =ᵐ[volume] u.repr) :
    u.representative = f :=
  u.mem.1.exists_continuous_two.unique ⟨u.continuous_representative, u.representative_ae⟩ ⟨hf, he⟩

theorem representative_add (v : A E) :
    (u + v).representative = u.representative + v.representative := by
  apply representative_unique _ (u.continuous_representative.add v.continuous_representative)
  have he := Space.repr_add u v
  replace he := he.filter_mono (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [vol_top]))
  exact (u.representative_ae.add v.representative_ae).trans he.symm

theorem representative_smul (c : ℝ) :
    (c • u).representative = c • u.representative := by
  apply representative_unique _ (u.continuous_representative.const_smul c)
  have he := Space.repr_smul c u
  replace he := he.filter_mono (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [vol_top]))
  exact (EventuallyEq.fun_comp u.representative_ae (c • ·)).trans he.symm

end A

namespace Data

variable (d : Data) (c : Choices)

def seedClass : P := WithLp.toLp 2
  ((d.qFree_mem c 2 (-1/2)).toSpace (orderedLayout 2),
    (d.kFree_mem c 1 (-3/2)).toSpace (orderedLayout 1))

theorem seedClass_fst_ae : (d.seedClass c).fst.repr =ᵐ[volume] d.qFree c := by
  rw [← vol_top]
  exact (d.qFree_mem c 2 (-1/2)).repr_toSpace _

theorem seedClass_snd_ae : (d.seedClass c).snd.repr =ᵐ[volume] d.kFree c := by
  rw [← vol_top]
  exact (d.kFree_mem c 1 (-3/2)).repr_toSpace _

theorem seedClass_fst : (d.seedClass c).fst.representative = d.qFree c :=
  A.representative_unique _ (d.qFree_smooth c).continuous (d.seedClass_fst_ae c).symm

theorem norm_seedClass : ENNReal.ofReal ‖d.seedClass c‖ = d.seedNorm c := by
  have he := pair_sq (d.seedClass c)
  have h₁ : ENNReal.ofReal ‖(d.seedClass c).fst‖ = orderedNorm ⊤ 2 (-1/2) (d.qFree c) :=
    (d.qFree_mem c 2 (-1/2)).ordered_norm
  have h₂ : ENNReal.ofReal ‖(d.seedClass c).snd‖ = orderedNorm ⊤ 1 (-3/2) (d.kFree c) :=
    (d.kFree_mem c 1 (-3/2)).ordered_norm
  rw [h₁, h₂] at he
  erw [seedNorm, pNorm, ← he, ENNReal.ofReal_pow (norm_nonneg (d.seedClass c)), one_div, ← ENNReal.rpow_two,
    ENNReal.rpow_rpow_inv two_ne_zero]

end Data

end Curvature.Extension.Classical
