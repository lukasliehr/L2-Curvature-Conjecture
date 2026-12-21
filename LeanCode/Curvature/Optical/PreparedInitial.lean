import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Optical.PreparedInitial.Exterior

/-!
# Spatial bounds for an initial phase with affine exterior

Proposition 29.19 (`sc:optical:prepared-initial`). The global
ranges are compact: each is the image of the compact part with
one additional value from the exterior. This includes the case
of an empty compact set without a minimum over an empty domain.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PreparedInitial
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

open Angular (Sphere Space)

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

def slopeValues (u : Space × Sphere → ℝ) :=
  range (fun z : Space × Sphere => ‖Dx u z.2 z.1‖)

def hessianValues (u : Space × Sphere → ℝ) :=
  range (fun z : Space × Sphere => ‖Dxx u z.2 z.1‖)

def c₀ (u : Space × Sphere → ℝ) : ℝ := sInf (slopeValues u)
def C₀ (u : Space × Sphere → ℝ) : ℝ := sSup (slopeValues u)
def M₀ (u : Space × Sphere → ℝ) : ℝ := sSup (hessianValues u)

variable {u : Space × Sphere → ℝ} {K : Set Space}

private theorem compact_range (hk : IsCompact K) {f : Space × Sphere → ℝ} {b : ℝ}
    (hf : Continuous f) (he : ∀ x ∉ K, ∀ w, f (x,w) = b) :
    IsCompact (range f) ∧ b ∈ range f := by
  let w : Sphere := ⟨Sobolev.axis (0 : Fin 3),by simp [Sobolev.norm_axis]⟩
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  have hx : (|B| + 1) • w.val ∉ K := by
    intro h
    have hh := hB _ h
    rw [id_eq,norm_smul,Real.norm_of_nonneg (by positivity),norm_eq_of_mem_sphere w,mul_one] at hh
    linarith [le_abs_self B]
  have hb : b ∈ range f := ⟨(_,w),he _ hx w⟩
  refine ⟨?_,hb⟩
  have hr : range f = insert b (f '' (K ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨⟨x,z⟩,rfl⟩
      by_cases h : x ∈ K
      · exact Or.inr ⟨(x,z),⟨h,trivial⟩,rfl⟩
      · exact Or.inl (he _ h z)
    · rintro (rfl|⟨p,_,rfl⟩)
      · exact hb
      · exact mem_range_self _
  rw [hr]
  exact ((hk.prod isCompact_univ).image hf).insert b

structure Bounds (u : Space × Sphere → ℝ) : Prop where
  positive : 0 < c₀ u
  min_le_one : c₀ u ≤ 1
  one_le_max : 1 ≤ C₀ u
  nonnegative : 0 ≤ M₀ u
  estimates : ∀ x w, c₀ u ≤ ‖Dx u w x‖ ∧ ‖Dx u w x‖ ≤ C₀ u ∧ ‖Dxx u w x‖ ≤ M₀ u
  attained : c₀ u ∈ slopeValues u ∧ C₀ u ∈ slopeValues u ∧ M₀ u ∈ hessianValues u

private theorem op_norm_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space × Sphere → Space →L[ℝ] E} (hc : Continuous f) :
    Continuous (fun z => ‖f z‖) := hc.norm

theorem bounds (hu : ContMDiff M 𝓘(ℝ,ℝ) ∞ u) (hk : IsCompact K)
    (ha : AffineOutside u K) (hr : Regular u) : Bounds u := by
  have hs : IsCompact (slopeValues u) ∧ 1 ∈ slopeValues u :=
    compact_range hk (continuous_Dx hu).norm fun x hx w => by
      rw [(spatial_exterior hk ha hx w).1,innerSL_apply_norm,norm_eq_of_mem_sphere w]
  have hc := op_norm_continuous (E := Space →L[ℝ] ℝ) (continuous_Dxx hu)
  have ht : IsCompact (hessianValues u) ∧ 0 ∈ hessianValues u :=
    compact_range hk hc fun x hx w => by
      rw [(spatial_exterior hk ha hx w).2]; exact ContinuousLinearMap.opNorm_zero
  have hl : IsLeast (slopeValues u) (c₀ u) := hs.1.isLeast_sInf ⟨_,hs.2⟩
  have hb : IsGreatest (slopeValues u) (C₀ u) := hs.1.isGreatest_sSup ⟨_,hs.2⟩
  have hh : IsGreatest (hessianValues u) (M₀ u) := ht.1.isGreatest_sSup ⟨_,ht.2⟩
  refine ⟨?_,hl.2 hs.2,hb.2 hs.2,hh.2 ht.2,
    fun x w => ⟨hl.2 ⟨(x,w),rfl⟩,hb.2 ⟨(x,w),rfl⟩,hh.2 ⟨(x,w),rfl⟩⟩,hl.1,hb.1,hh.1⟩
  obtain ⟨⟨x,w⟩,he⟩ := hl.1
  exact (norm_pos_iff.mpr (first_ne hr x w)).trans_eq he

theorem empty (ha : AffineOutside u ∅) : M₀ u = 0 := by
  have he : hessianValues u = {0} := by
    ext y
    constructor
    · rintro ⟨⟨x,w⟩,rfl⟩
      exact ((congrArg norm (spatial_exterior isCompact_empty ha (notMem_empty x) w).2).trans
        ContinuousLinearMap.opNorm_zero : ‖Dxx u w x‖ = 0)
    · rintro rfl
      let w : Sphere := ⟨Sobolev.axis (0 : Fin 3),by simp [Sobolev.norm_axis]⟩
      exact ⟨(0,w),(congrArg norm (spatial_exterior isCompact_empty ha (notMem_empty _) w).2).trans
        ContinuousLinearMap.opNorm_zero⟩
  rw [M₀,he,csSup_singleton]

end Curvature.Optical.PreparedInitial
