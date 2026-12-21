import Curvature.Geometry.TimeCut.Parametrization.Regular

/-!
# The normal parametrization of the induced cut

Lemma 134.9 (`st:finite-P1:cauchy-restriction`). Restrict the real path
derivative to the smaller interval, then use the full-rank inclusion
to identify the resulting tangent with the cut normal velocity.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Structure
open Harmonic (X)
open Temporal

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold S ∞ N]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (C : Structure I t K)
    (h : Space I g J t) (P : Parametrization I g J t F) (hK : K.carrier ⊆ J.carrier)

include h in
theorem product_velocity (s : ℝ) (hs : s ∈ K.carrier) (x : N) (a : Cut t K) :
    letI := C.charts
    P.restrict hK (s,x) ∈ (extChartAt R a).source →
      HasDerivWithinAt (fun r => extChartAt R a (P.restrict hK (r,x)))
        (chartD R a (P.restrict hK (s,x))
          (Curvature.normalVelocity R (C.metric g) (t ∘ Subtype.val) (P.restrict hK (s,x))))
        K.carrier s := by
  letI := C.charts
  letI := C.manifold
  intro ha
  let Y : ℝ → Cut t K := fun r => P.restrict hK (r,x)
  have he : EqOn (Subtype.val ∘ Y) (fun r => F (r,x)) K.carrier :=
    fun _ hr => P.restrict_val hK hr x
  have hr : ContMDiffOn 𝓘(ℝ, ℝ) R 1 Y K.carrier :=
    fun r hr => C.corestrictWithinAt (by simp) (((P.path_regular x).mono hK).congr he r hr)
  have hd := ((P.path_regular x).mdifferentiableOn (by simp) _ (hK hs)).hasMFDerivWithinAt
  have hpush : mfderivWithin 𝓘(ℝ, ℝ) I (Subtype.val ∘ Y) K.carrier s (1:ℝ) =
      Curvature.normalVelocity I g t (Y s).val := by
    have h₁ : (mfderivWithin 𝓘(ℝ, ℝ) I (Subtype.val ∘ Y) K.carrier s : ℝ →L[ℝ] E) =
        (mfderivWithin 𝓘(ℝ, ℝ) I (fun r => F (r,x)) J.carrier s : ℝ →L[ℝ] E) :=
      (mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := I) he hs).trans
        ((hd.mono hK).mfderivWithin (K.uniqueDiff.uniqueMDiffOn _ hs))
    have h₂ := congrArg (fun q => (Curvature.normalVelocity I g t q : E)) (he hs)
    exact (DFunLike.congr_fun h₁ (1:ℝ)).trans ((P.path_velocity (hK hs) x).trans h₂.symm)
  have hc := (C.smooth.mdifferentiable (by simp) (Y s)).hasMFDerivAt
  have hdy := (hr.mdifferentiableOn (by simp) _ hs).hasMFDerivWithinAt
  rw [(hc.comp_hasMFDerivWithinAt s hdy).mfderivWithin (K.uniqueDiff.uniqueMDiffOn _ hs)] at hpush
  have hv : mfderivWithin 𝓘(ℝ, ℝ) R Y K.carrier s (1:ℝ) =
      Curvature.normalVelocity R (C.metric g) (t ∘ Subtype.val) (Y s) := by
    apply (C.invertible (Y s)).injective
    rw [C.normalVelocity h.slab.metric h.slab.clock]
    exact hpush
  have hh := chart_derivWithin hr hs ha
  rw [hv] at hh
  exact hh

include h in
theorem parametrization :
    letI := C.charts
    Parametrization R (C.metric g) K (t ∘ Subtype.val) (P.restrict hK) := by
  letI := C.charts
  exact ⟨P.restrict_embedding hK,P.restrict_onto hK,P.restrict_level hK,
    fun _ hs => C.slice_smooth P hK hs,fun _ hs => C.slice_immersion P hK hs,
    C.product_regular P hK,C.product_velocity h P hK⟩

theorem inverse_product (p : Cut t K) :
    letI := C.charts
    (C.parametrization h P hK).homeo.symm p = (⟨t p.val,p.property⟩,P.label p.val) := by
  letI := C.charts
  let Q := C.parametrization h P hK
  obtain ⟨⟨s,x⟩,rfl⟩ := Q.homeo.surjective p
  have he : (Q.homeo (s,x)).val = P.homeo (K.inclusion hK s,x) :=
    P.restrict_val hK s.property x
  apply Prod.ext
  · exact Subtype.ext (Q.fst_inverse _)
  change (Q.homeo.symm (Q.homeo (s,x))).2 = (P.homeo.symm (Q.homeo (s,x)).val).2
  rw [he,Q.homeo.symm_apply_apply,P.homeo.symm_apply_apply]

end Curvature.TimeCut.Structure
