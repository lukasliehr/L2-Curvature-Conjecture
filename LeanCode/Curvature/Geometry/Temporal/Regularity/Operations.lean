import Curvature.Geometry.ParameterRegularity
import Curvature.Geometry.LocalInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operations on regular parameter fields

For `st:fd010-1:normal-regularity`, the spatial differential, Gram
form and orthogonal projection are built from smooth postcomposition
and finite collections of spatial derivatives. Inversion is only used
on the open set of invertible linear maps.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter.Regular

open Sobolev (Domain axis)

variable {d : ℕ} {I : Set ℝ} {U : Set (Domain d)}
    {E F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : ℝ × Domain d → E}

theorem post (hf : Regular I U f) {Φ : E → F} (hΦ : ContDiff ℝ ∞ Φ) :
    Regular I U (fun z => Φ (f z)) :=
  hf.comp isOpen_univ hΦ.contDiffOn (mapsTo_univ _ _)

theorem const (hf : Regular I U f) (b : F) : Regular I U (fun _ => b) :=
  hf.post (contDiff_const (c := b))

theorem neg (hf : Regular I U f) : Regular I U (fun z => -f z) :=
  hf.post contDiff_id.neg

theorem add (hf : Regular I U f) (hg : Regular I U g) : Regular I U (fun z => f z + g z) :=
  (hf.prod hg).post (contDiff_fst.add contDiff_snd)

theorem sub (hf : Regular I U f) (hg : Regular I U g) : Regular I U (fun z => f z - g z) :=
  (hf.prod hg).post (contDiff_fst.sub contDiff_snd)

theorem smul {u : ℝ × Domain d → ℝ} (hu : Regular I U u) (hf : Regular I U f) :
    Regular I U (fun z => u z • f z) :=
  (hu.prod hf).post (contDiff_fst.smul contDiff_snd)

theorem clm_apply {L : ℝ × Domain d → E →L[ℝ] F} (hl : Regular I U L) (hf : Regular I U f) :
    Regular I U (fun z => L z (f z)) :=
  (hl.prod hf).post (contDiff_fst.clm_apply contDiff_snd)

theorem clm_comp {L : ℝ × Domain d → E →L[ℝ] F} {K : ℝ × Domain d → B →L[ℝ] E}
    (hl : Regular I U L) (hk : Regular I U K) :
    Regular I U (fun z => (L z).comp (K z)) :=
  (hl.prod hk).post (contDiff_fst.clm_comp contDiff_snd)

theorem flip {L : ℝ × Domain d → E →L[ℝ] F →L[ℝ] B} (hl : Regular I U L) :
    Regular I U (fun z => (L z).flip) :=
  let A : (E →L[ℝ] F →L[ℝ] B) →L[ℝ] F →L[ℝ] E →L[ℝ] B :=
    (ContinuousLinearMap.flipₗᵢ ℝ E F B).toContinuousLinearEquiv.toContinuousLinearMap
  hl.post (Φ := A) (by apply ContinuousLinearMap.contDiff)

theorem inverse [CompleteSpace E] {L : ℝ × Domain d → E →L[ℝ] F} (hl : Regular I U L)
    (hi : ∀ z ∈ I ×ˢ U, (L z).IsInvertible) :
    Regular I U (fun z => (L z).inverse) := by
  let V := {u : E →L[ℝ] F | u.IsInvertible}
  have ho : IsOpen V := ContinuousLinearEquiv.isOpen
  have hc : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse V :=
    ho.contDiffOn_iff.mpr fun _ hu => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hu
  exact hl.comp ho hc fun z hz => hi z hz

theorem invSqrt {u : ℝ × Domain d → ℝ} (hu : Regular I U u) (hp : ∀ z ∈ I ×ˢ U, 0 < u z) :
    Regular I U (fun z => (Real.sqrt (u z))⁻¹) := by
  have hc : ContDiffOn ℝ ∞ (fun t => (Real.sqrt t)⁻¹) (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun _ ht =>
      (Real.contDiffAt_sqrt (ne_of_gt ht)).inv (Real.sqrt_pos.mpr ht).ne'
  exact hu.comp isOpen_Ioi hc (fun z hz => hp z hz)

theorem spatialD_regular (hf : Regular I U f) : Regular I U (spatialD f) := by
  classical
  have h (s : Finset (Fin d)) : Regular I U (fun z => ∑ i ∈ s,
      (EuclideanSpace.proj i : Domain d →L[ℝ] ℝ).smulRight (Parameter.space i f z)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact hf.const _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hf.space i).post
        ((ContinuousLinearMap.smulRightL ℝ (Domain d) E) (EuclideanSpace.proj i)).contDiff).add ih
  exact h Finset.univ

theorem fderiv_space (hf : Regular I U f) :
    Regular I U (fun z => fderiv ℝ (fun y => f (z.1,y)) z.2) :=
  hf.spatialD_regular.congr fun _ hz => (hf.hasSpatialD hz).fderiv

end Curvature.Parameter.Regular
