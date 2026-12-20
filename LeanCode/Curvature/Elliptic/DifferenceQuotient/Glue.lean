import Curvature.Elliptic.DifferenceQuotient

/-!
# Gluing local weak derivatives

For `st:cz-b:difference-quotient` we need a single weak array on
the open domain. A compact exhaustion of the open subtype chooses
countably many neighbourhoods. They need not be nested.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}

def SquareLocal {E : Type*} [NormedAddCommGroup E] (Ω : Opens (Domain d))
    (u : Domain d → E) : Prop :=
  ∀ K : Set (Domain d), K ⊆ Ω → IsCompact K → MemLp u 2 (volume.restrict K)

theorem SquareLocal.integrable {E : Type*} [NormedAddCommGroup E] {u : Domain d → E}
    (hu : SquareLocal Ω u) : LocallyIntegrableOn u Ω := by
  apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
  intro K hk hc
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  exact (hu K hk hc).integrable (by norm_num)

theorem glue_derivatives {u : Domain d → ℝ} {vs : List (Domain d)}
    (hu : SquareLocal Ω u)
    (h : ∀ K : Set (Domain d), K ⊆ Ω → IsCompact K → ∃ (V : Opens (Domain d)) (g : Domain d → ℝ),
      K ⊆ V ∧ V ≤ Ω ∧ HasWeakDeriv volume V vs u g ∧ MemLp g 2 (volume.restrict (V : Set (Domain d)))) :
    ∃ g, SquareLocal Ω g ∧ HasWeakDeriv volume Ω vs u g := by
  classical
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let S := CompactExhaustion.choice Ω
  let B (n) : Set (Domain d) := Subtype.val '' S n
  have hs (n) : B n ⊆ Ω := by rintro x ⟨z,_,rfl⟩; exact z.property
  choose V G hB hV hd hm using fun n => h (B n) (hs n) ((S.isCompact n).image continuous_subtype_val)
  have hc (K : Set (Domain d)) (hk : K ⊆ Ω) (hK : IsCompact K) : ∃ n, K ⊆ V n := by
    have he : Subtype.val '' (Subtype.val ⁻¹' K : Set Ω) = K :=
      image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hk)
    have h' : IsCompact (Subtype.val ⁻¹' K : Set Ω) := Subtype.isCompact_iff.mpr (he.symm ▸ hK)
    obtain ⟨n,hn⟩ := S.exists_superset_of_isCompact h'
    exact ⟨n,(he.symm.subset.trans (image_mono hn)).trans (hB n)⟩
  let g (x : Domain d) := if hx : x ∈ Ω then G (S.find ⟨x,hx⟩) x else 0
  have agree (n) : g =ᵐ[volume.restrict (V n : Set (Domain d))] G n := by
    have hi (m) : ∀ᵐ x ∂(volume : Measure (Domain d)), x ∈ V n ⊓ V m → G m x = G n x :=
      (ae_restrict_iff' (V n ⊓ V m).isOpen.measurableSet).mp
        (((hd m).restrict inf_le_right).unique ((hd n).restrict inf_le_left))
    apply (ae_restrict_iff' (V n).isOpen.measurableSet).mpr
    filter_upwards [ae_all_iff.mpr hi] with x hx hxn
    have ho : x ∈ Ω := hV n hxn
    rw [show g x = G (S.find ⟨x,ho⟩) x from dif_pos ho]
    exact hx _ ⟨hxn,hB _ ⟨⟨x,ho⟩,S.mem_find _,rfl⟩⟩
  have hg : SquareLocal Ω g := by
    intro K hk hK
    obtain ⟨n,hn⟩ := hc K hk hK
    exact ((hm n).ae_eq (agree n).symm).mono_measure (Measure.restrict_mono_set _ hn)
  refine ⟨g,hg,hu.integrable,hg.integrable,fun φ => ?_⟩
  obtain ⟨n,hn⟩ := hc _ φ.tsupport_subset φ.hasCompactSupport
  let ψ : 𝓓(V n,ℝ) := ⟨φ,φ.contDiff,φ.hasCompactSupport,hn⟩
  have hh := ((hd n).congr EventuallyEq.rfl (agree n).symm).equation ψ
  rw [← directional_testD] at hh ⊢
  exact hh

end Curvature.Elliptic.DifferenceQuotient
