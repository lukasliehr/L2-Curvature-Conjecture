import Curvature.Exterior.Scale
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The affine map between the two closed cylinders

For `st:fd094-1:rescale`, the spatial coordinates range over the
whole vector space. The image of the shorter or longer rescaled
interval is exactly the original interval, including both faces.
-/

open Set
open scoped ContDiff Pointwise

namespace Curvature.Exterior.Rescale

open Einstein (X SpatialVector point)
open Einstein.BottomConstraints (domain inside)

theorem placement_smooth (R : ℝ) (c : SpatialVector) : ContDiff ℝ ∞ (placement R c) :=
  contDiff_const.add (contDiff_id.const_smul (lengthScale R))

theorem placement_deriv (R : ℝ) (c : SpatialVector) (z : X) :
    fderiv ℝ (placement R c) z = lengthScale R • ContinuousLinearMap.id ℝ X :=
  (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (lengthScale R)).const_add (point 0 c)).fderiv

theorem placement_deriv_apply (R : ℝ) (c : SpatialVector) (z v : X) :
    fderiv ℝ (placement R c) z v = lengthScale R • v := by
  rw [placement_deriv]
  rfl

variable {R : ℝ} {z : X}

theorem maps_domain (S : ℝ) (hR : 0 < R) (c : SpatialVector) :
    MapsTo (placement R c) (domain (S / lengthScale R) univ) (domain S univ) := by
  intro z hz
  refine ⟨?_,mem_univ _⟩
  rw [placement_time,mul_comm]
  exact ⟨mul_nonneg hz.1.1 (scale_pos hR).le,(le_div_iff₀ (scale_pos hR)).mp hz.1.2⟩

theorem maps_inside (S : ℝ) (hR : 0 < R) (c : SpatialVector) :
    MapsTo (placement R c) (inside (S / lengthScale R) univ) (inside S univ) := by
  intro z hz
  refine ⟨?_,mem_univ _⟩
  rw [placement_time,mul_comm]
  exact ⟨mul_pos hz.1.1 (scale_pos hR),(lt_div_iff₀ (scale_pos hR)).mp hz.1.2⟩

theorem image_domain (S : ℝ) (hR : 0 < R) (c : SpatialVector) :
    placement R c '' domain (S / lengthScale R) univ = domain S univ := by
  refine Subset.antisymm (maps_domain S hR c).image_subset ?_
  intro w hw
  let z := (lengthScale R)⁻¹ • (w - point 0 c)
  have he : placement R c z = w := by
    rw [placement,show lengthScale R • z = w - point 0 c from
      smul_inv_smul₀ (scale_pos hR).ne' _,add_sub_cancel]
  refine ⟨z,⟨?_,mem_univ _⟩,he⟩
  have ht := hw.1
  rw [← he,placement_time,mul_comm] at ht
  exact ⟨nonneg_of_mul_nonneg_left ht.1 (scale_pos hR),(le_div_iff₀ (scale_pos hR)).mpr ht.2⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every field is differentiated in the same ambient coordinates. -/
theorem derivative (f : X → F) (R : ℝ) (c : SpatialVector) (z : X) :
    fderiv ℝ (f ∘ placement R c) z = lengthScale R • fderiv ℝ f (placement R c z) := by
  change fderiv ℝ (fun w : X => f (point 0 c + lengthScale R • w)) z = _
  rw [fderiv_comp_smul (f := fun x => f (point 0 c + x)),fderiv_comp_add_left]
  rfl

/-- On the closed slab one must transform the derivative domain as well
as its base point. No value off that slab enters the formula. -/
theorem derivativeWithin (f : X → F) {S : ℝ} (hS : 0 < S) (hR : 0 < R) (c : SpatialVector)
    (hz : z ∈ domain (S / lengthScale R) univ) :
    fderivWithin ℝ (f ∘ placement R c) (domain (S / lengthScale R) univ) z =
      lengthScale R • fderivWithin ℝ f (domain S univ) (placement R c z) := by
  let D := domain (S / lengthScale R) univ
  have hu := Einstein.BottomConstraints.domain_unique (div_pos hS (scale_pos hR)) isOpen_univ z hz
  have ht : point 0 c +ᵥ (lengthScale R • D) = domain S univ := by
    rw [← Set.image_vadd,← Set.image_smul,Set.image_image]
    exact image_domain S hR c
  change fderivWithin ℝ (fun w : X => f (point 0 c + lengthScale R • w)) D z = _
  rw [fderivWithin_comp_smul (f := fun x => f (point 0 c + x)) _ hu,
    fderivWithin_comp_add_left,ht]
  rfl

theorem germ {S : ℝ} {f : X → F} (hR : 0 < R) (c : SpatialVector)
    (hf : ∀ w ∈ domain S univ, Coarea.ExtendsAt ∞ (domain S univ) w f)
    (hz : z ∈ domain (S / lengthScale R) univ) :
    Coarea.ExtendsAt ∞ (domain (S / lengthScale R) univ) z (f ∘ placement R c) := by
  have hm := maps_domain S hR c
  obtain ⟨g,U,ho,hu,hg,he⟩ := hf _ (hm hz)
  have hp := placement_smooth R c
  exact ⟨g ∘ placement R c,_,ho.preimage hp.continuous,hu,
    hg.comp hp.contDiffOn (mapsTo_preimage _ _),fun _ h => he ⟨hm h.1,h.2⟩⟩

end Curvature.Exterior.Rescale
