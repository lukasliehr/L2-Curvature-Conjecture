import Curvature.Heat.Plane.Bundle
import Curvature.Analysis.Partition

/-!
# Local test frames of the complexified bundle

In `st:heat-a:form-domain`(2), smoothness is checked before mapping into
the Borel frame. The real orthonormalization works on the whole
trivialization, and a compact smooth cutoff is identically one on the
smaller open set.
-/

open Filter MeasureTheory Set Bundle FiberBundle Module
open scoped ENNReal Bundle ContDiff Topology InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev Complexified Hilbert.Sections

local notation "I" => 𝓘(ℝ,X)

variable (B : BundleData)

theorem exists_frame_tests (a : X) :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ∃ t : Fin (finrank ℝ B.A) → B.tests,
      (∀ i x, ‖(t i).val x‖ ≤ 1) ∧
        ∀ x ∈ U, Orthonormal ℂ (fun i => (t i).val x) := by
  let e := trivializationAt B.A B.V a
  let w := orthonormalizedFrame (e.localFrame (finBasis ℝ B.A))
  have hw : IsLocalFrameOn I B.A ∞ w e.baseSet ∧
      ∀ x ∈ e.baseSet, Orthonormal ℝ (fun i => w i x) :=
    orthonormalize_frame (e.isLocalFrameOn_localFrame_baseSet I ∞ (finBasis ℝ B.A))
  obtain ⟨χ,hχ,hb,hk,hs,⟨U,ho,ha,hU⟩,_⟩ :=
    euclidean_cutoff (isCompact_singleton (x := a)) e.open_baseSet
      (singleton_subset_iff.mpr (mem_baseSet_trivializationAt B.A B.V a))
  have hχ' : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ := contMDiff_iff_contDiff.mpr hχ
  have ht (i : Fin (finrank ℝ B.A)) : B.complex (χ • w i) 0 ∈ B.tests := by
    constructor
    · rw [SmoothOn,B.re_complex,B.im_complex]
      exact ⟨(hχ'.contMDiffOn.smul_section_of_tsupport e.open_baseSet hs
        (hw.1.contMDiffOn i)).contMDiffOn,contMDiffOn_zeroSection ℝ B.V⟩
    · refine ⟨tsupport χ,hk,fun x hx => ?_⟩
      simp [complex,image_eq_zero_of_notMem_tsupport hx]
  let t (i) : B.tests := ⟨_,ht i⟩
  have he (i) (x) : (t i).val x = embed (χ x • w i x) := by
    simp [t,complex,ofPair]
  refine ⟨U ∩ e.baseSet,ho.inter e.open_baseSet,
    ⟨ha (mem_singleton a),mem_baseSet_trivializationAt B.A B.V a⟩,t,?_,?_⟩
  · intro i x
    rw [he,LinearIsometry.norm_map,norm_smul]
    by_cases hx : x ∈ e.baseSet
    · rw [(hw.2 x hx).1 i,mul_one,Real.norm_eq_abs,abs_of_nonneg (hb x).1]
      exact (hb x).2
    · have h₀ : χ x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
      simp [h₀]
  · intro x hx
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [he,he,hU x hx.1,one_smul,one_smul,inner_embed,orthonormal_iff_ite.mp (hw.2 x hx.2)]
    split <;> simp

end Curvature.Heat.Plane.BundleData
