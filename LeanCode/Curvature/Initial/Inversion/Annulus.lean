import Curvature.Initial.Inversion.Annulus.Multiplier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Punctured tests inside the annular frequency domain

For `st:initial-inversion:setting`, use compactly supported smooth
functions on the full frequency space which vanish in a neighborhood
of zero. Both powers of the radius preserve this subspace.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Inversion
set_option maxHeartbeats 450000
open Angular (Space)
open Sobolev (L2Class)

def S₀ : Submodule ℂ (Space → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ 0 ∉ tsupport u}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  add_mem' := by
    rintro u v ⟨hu,huk,hu₀⟩ ⟨hv,hvk,hv₀⟩
    refine ⟨hu.add hv,huk.add hvk,?_⟩
    exact fun h => (tsupport_add u v h).elim hu₀ hv₀
  smul_mem' := by
    rintro c u ⟨hu,huk,hu₀⟩
    refine ⟨contDiff_const.smul hu,?_,?_⟩
    · exact huk.smul_left (f := fun _ => c)
    exact fun h => hu₀ (tsupport_smul_subset_right (fun _ => c) u h)

namespace S₀

/-- Smoothness away from the origin suffices for the zero extension
of a test supported in a compact subset of the punctured space. -/
theorem of_punctured {u : Space → ℂ} (hu : ContDiffOn ℝ ∞ u {0}ᶜ) (hz : u 0 = 0)
    {K : Set Space} (hk : IsCompact K) (h₀ : 0 ∉ K)
    (hs : ∀ ξ : Space, ξ ≠ 0 → ξ ∉ K → u ξ = 0) : u ∈ S₀ := by
  have he : tsupport u ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro ξ hξ
    by_contra hn
    by_cases h : ξ = 0
    · subst ξ; exact hξ hz
    exact hξ (hs ξ h hn)
  have hn : 0 ∉ tsupport u := fun h => h₀ (he h)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) he,hn⟩
  intro ξ
  by_cases h : ξ = 0
  · subst ξ
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact hu.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds h)

variable (u : S₀)

theorem smooth : ContDiff ℝ ∞ u.val := u.property.1
theorem compact : HasCompactSupport u.val := u.property.2.1
theorem away : 0 ∉ tsupport u.val := u.property.2.2
theorem at_zero : u.val 0 = 0 := image_eq_zero_of_notMem_tsupport (away u)

theorem in_band : ∃ B : Band, tsupport u.val ⊆ B.shell := by
  by_cases hn : (tsupport u.val).Nonempty
  · have hk : IsCompact (tsupport u.val) := compact u
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn continuous_norm.continuousOn
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hn continuous_norm.continuousOn
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr (fun he => away u (he ▸ hx))
    exact ⟨⟨‖x‖,‖y‖,hp,hmin hy⟩,fun _ hz => ⟨hmin hz,hmax hz⟩⟩
  exact ⟨⟨1,1,one_pos,le_rfl⟩,fun z hz => (hn ⟨z,hz⟩).elim⟩

theorem mem : MemLp u.val 2 volume :=
  (smooth u).continuous.memLp_of_hasCompactSupport (compact u)

def value : Dstar := by
  refine ⟨(mem u).toLp _,?_⟩
  obtain ⟨B,hB⟩ := in_band u
  refine ⟨B,?_⟩
  filter_upwards [(mem u).coeFn_toLp] with ξ he hx
  exact he.trans (image_eq_zero_of_notMem_tsupport (fun hz => hx (hB hz)))

theorem value_ae : ⇑(value u).val =ᵐ[volume] u.val := (mem u).coeFn_toLp

def inclusion : S₀ →ₗ[ℂ] Dstar where
  toFun := value
  map_add' u v := by
    apply Subtype.ext
    apply Lp.ext
    exact (value_ae (u+v)).trans
      (((value_ae u).add (value_ae v)).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c u := by
    apply Subtype.ext
    apply Lp.ext
    exact (value_ae (c • u)).trans
      (((value_ae u).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)

theorem injective : Function.Injective inclusion := by
  intro u v he
  have he' : (value u).val = (value v).val := congrArg Subtype.val he
  apply Subtype.ext
  exact Measure.eq_of_ae_eq ((value_ae u).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun z : L2Class 3 ℂ => ⇑z) he')).trans (value_ae v)))
    (smooth u).continuous (smooth v).continuous

private theorem scale_mem {m : Space → ℝ} (hm : ∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) :
    (fun ξ => m ξ • u.val ξ) ∈ S₀ := by
  have hz : 0 ∉ tsupport (fun ξ => m ξ • u.val ξ) :=
    fun h => away u (tsupport_smul_subset_right m _ h)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,(compact u).smul_left (f := m),hz⟩
  intro ξ
  by_cases h : ξ = 0
  · subst ξ
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  exact (hm ξ h).smul (smooth u).contDiffAt

def multiply : S₀ := ⟨_,scale_mem u (m := norm) fun _ hx => contDiffAt_norm ℝ hx⟩

def divide : S₀ :=
  ⟨_,scale_mem u (m := fun ξ => ‖ξ‖⁻¹) fun _ hx =>
    (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)⟩

theorem multiply_ae : value (multiply u) = radius (value u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [value_ae (multiply u),radius_ae (value u),value_ae u] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

theorem divide_ae : value (divide u) = radius.symm (value u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [value_ae (divide u),inverse_ae (value u),value_ae u] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

theorem divide_multiply : divide (multiply u) = u := by
  apply injective
  change value (divide (multiply u)) = value u
  rw [divide_ae,multiply_ae,LinearEquiv.symm_apply_apply]

theorem multiply_divide : multiply (divide u) = u := by
  apply injective
  change value (multiply (divide u)) = value u
  rw [multiply_ae,divide_ae,LinearEquiv.apply_symm_apply]

end S₀
end Curvature.Initial.Inversion
