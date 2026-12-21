import Curvature.FIO.Homogeneous.Second

/-!
# Scalar homogeneous energy target

Lemma `sc:fio:homogeneous-target`. The unique test extension
is a complex-linear isometric equivalence onto physical L². The
first-order inclusion uses the given L² representative. The
ordered weak second derivatives are retained in both slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.FIO.Homogeneous
open Sobolev (L2Class axis Hs)
open Sobolev.Homogeneous (Test)

/-- There is a unique linear isometry on the completion satisfying the
Fourier prescription on the original smooth compactly supported core. -/
theorem absolute_unique :
    ∃! D : Dot →ₗᵢ[ℂ] Scalar, ∀ φ : Test ℂ, ⇑(frequency (D (test φ))) =ᵐ[volume]
      fun ξ => ‖ξ‖ • frequency (testClass φ) ξ :=
  ⟨operator,test_formula,fun D h => uniqueness D h⟩

theorem absolute_physical {v : Dot} {f : Scalar} (hv : ⇑v.value =ᵐ[volume] ⇑f) :
    absolute v = frequency.symm ((radial_mem hv).toLp _) := by
  apply frequency.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact Lp.ext ((formula hv).trans (radial_mem hv).coeFn_toLp.symm)

theorem second (v : Dot) :
    absolute v ∈ Set.range (Hs.physical (d := 3) (E := ℂ) zero_le_one) ↔
      ∃ (g : Fin 3 → Scalar) (h : Fin 3 → Fin 3 → Scalar),
        Partials (absolute v) g ∧ Hessian v h ∧
        (∑ k, ‖g k‖^2) = ∑ j, ∑ k, ‖h j k‖^2 := by
  constructor
  · intro hm
    obtain ⟨h,hh⟩ := (second_iff v).mp hm
    obtain ⟨g,hg⟩ := (integrable_iff_partials _).mp ((integrable_iff_one _).mpr hm)
    exact ⟨g,h,hg,hh,second_norm hg hh⟩
  · exact fun ⟨_,h,_,hh,_⟩ => (second_iff v).mpr ⟨h,hh⟩

end Curvature.FIO.Homogeneous
