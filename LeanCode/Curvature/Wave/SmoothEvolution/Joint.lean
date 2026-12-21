import Curvature.Wave.SmoothEvolution.Derivative
import Curvature.Wave.TimeMultipliers.Mixed
import Curvature.Optical.Background.Partials
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Joint regularity from Sobolev curves

For `st:fm020-2:smooth-evolution`, differentiation consumes one spatial
order. Prove the joint differential on the open strip and pass it to the
caps using the continuity of the partial differentials on the closed slab.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ} {s T : ℝ} {k : ℕ}

set_option maxHeartbeats 450000

private theorem slab_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f A : Point d → E} {B : Point d → Eucl d →L[ℝ] E}
    (hT : 0 < T) (hf : ContinuousOn f (slab T))
    (ha : ContDiffOn ℝ k A (slab T)) (hb : ContDiffOn ℝ k B (slab T))
    (h₁ : ∀ p ∈ slab T, HasDerivWithinAt (fun t => f (t,p.2)) (A p) (Icc 0 T) p.1)
    (h₂ : ∀ p ∈ slab T, HasFDerivAt (fun x => f (p.1,x)) (B p) p.2) :
    ContDiffOn ℝ (k+1 : ℕ) f (slab T) := by
  let O := Ioo 0 T ×ˢ (univ : Set (Eucl d))
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hc : Convex ℝ O := (convex_Ioo 0 T).prod convex_univ
  have he : closure O = slab T := by
    rw [show O = _ from rfl, closure_prod_eq, closure_Ioo hT.ne, closure_univ]
    ext
    simp [slab]
  have hi : O ⊆ slab T := he ▸ subset_closure
  let L := ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  let A' (p : Point d) := L (A p)
  have ht : ContDiffOn ℝ k A' (slab T) := L.contDiff.comp_contDiffOn ha
  have hd := (Optical.continuous_partials (f := f) ho (ht.continuousOn.mono hi)
    (hb.continuousOn.mono hi) (fun p hp =>
      ((h₁ p (hi hp)).hasDerivAt (Icc_mem_nhds hp.1.1 hp.1.2)).hasFDerivAt)
    (fun p hp => h₂ p (hi hp))).2
  let D (p : Point d) := (A' p).coprod (B p)
  have hD : ContDiffOn ℝ k D (slab T) := by
    have H := (ht.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ (Eucl d)))).add
      (hb.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ (Eucl d))))
    exact H.congr fun p _ => (ContinuousLinearMap.comp_fst_add_comp_snd _ _).symm
  have hw (p : Point d) (hp : p ∈ slab T) : HasFDerivWithinAt f (D p) (slab T) p := by
    rw [← he]
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hc ho
      (fun z hz => (hf z (he ▸ hz)).mono hi) ?_
    exact (show Tendsto D (𝓝[O] p) (𝓝 (D p)) from (hD.continuousOn p hp).mono hi).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz using (hd z hz).fderiv.symm)
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin (slab_uniqueDiff hT)]
  exact ⟨fun p hp => (hw p hp).differentiableWithinAt, by simp,
    hD.congr fun p hp => (hw p hp).fderivWithin (slab_uniqueDiff hT p hp)⟩

variable [NeZero d]

/-- Evaluation with the supremum topology on the spatial representative. -/
def representativeMap (hs : (d : ℝ)/2 < s) {q : ℕ} :
    H d q s →L[ℝ] (Eucl d →ᵇ Eucl q) := by
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ (d : ℝ)/2).trans hs.le
  let R : H d q s →ₗ[ℝ] (Eucl d →ᵇ Eucl q) :=
    { toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
        (Hs.realRepresentative u) (Hs.realRepresentative_continuous hs u)
        _ (Hs.realRepresentative_bound hs u)
      map_add' := by
        intro u v
        have h : Hs.realRepresentative u + Hs.realRepresentative v =
            Hs.realRepresentative (u+v : H d q s) := by
          apply Hs.realRepresentative_unique hs _ (hs₀ := hs₀)
            ((Hs.realRepresentative_continuous hs u).add (Hs.realRepresentative_continuous hs v))
          rw [map_add]
          exact ((Hs.realRepresentative_ae hs u hs₀).add
            (Hs.realRepresentative_ae hs v hs₀)).trans (Lp.coeFn_add _ _).symm
        exact BoundedContinuousFunction.ext fun x => congrFun h.symm x
      map_smul' := by
        intro c u
        have h : c • Hs.realRepresentative u = Hs.realRepresentative (c • u : H d q s) := by
          apply Hs.realRepresentative_unique hs _ (hs₀ := hs₀)
            ((Hs.realRepresentative_continuous hs u).const_smul c)
          rw [map_smul]
          exact ((Hs.realRepresentative_ae hs u hs₀).const_smul c).trans (Lp.coeFn_smul c _).symm
        exact BoundedContinuousFunction.ext fun x => congrFun h.symm x }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := H d q s) (F := Eucl d →ᵇ Eucl q) R (embeddingConstant d s).toReal fun u => ?_
  exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (Hs.realRepresentative_bound hs u)

theorem representativeMap_apply (hs : (d : ℝ)/2 < s) (u : H d q s) (x : Eucl d) :
    representativeMap hs u x = Hs.realRepresentative u x := rfl

theorem representative_continuous (hs : (d : ℝ)/2 < s) {u : ℝ → H d q s}
    (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun p : Point d => Hs.realRepresentative (u p.1) p.2) (slab T) := by
  have h : ContinuousOn (fun p : Point d => representativeMap hs (u p.1)) (slab T) :=
    (representativeMap (q := q) hs).continuous.comp_continuousOn
      (hu.comp continuous_fst.continuousOn (fun _ hp => hp))
  exact continuous_eval.comp_continuousOn (h.prodMk continuous_snd.continuousOn)

omit [NeZero d] in
theorem representative_spatialD (hs : 1 + (d : ℝ)/2 < s+1)
    (j : Fin d) (u : H d q (s+1)) (x : Eucl d) :
    fderiv ℝ (Hs.realRepresentative u) x (axis j) =
      Hs.realRepresentative (spatialD s j u) x := by
  have h := Hs.real_partial_representative (k := 1) (α := Pi.single j 1)
    (by simpa using hs) u (by simp)
  rw [List.perm_singleton.mp (single_coordinate_perm j).symm] at h
  refine (congrFun h x).trans ?_
  unfold spatialD
  rw [ContinuousLinearMap.comp_apply, Hs.realRepresentative, Hs.realRepresentative]
  change Complexified.realPart _ ((derivativeOp (s+1) (Pi.single j 1) u).val.representative x) =
    Complexified.realPart _ ((lower _ (derivativeOp (s+1) (Pi.single j 1) u)).val.representative x)
  apply congrArg
  rw [Hs.representative_integral, Hs.representative_integral]
  apply integral_congr_ae
  filter_upwards [lower_frequency (r := s) (by simp)
    (derivativeOp (s+1) (Pi.single j 1) u)] with ξ hξ
  rw [hξ]

omit [NeZero d] in
private theorem spatial_differential (hs : 1 + (d : ℝ)/2 < s+1)
    (u : H d q (s+1)) (x : Eucl d) :
    HasFDerivAt (𝕜 := ℝ) (Hs.realRepresentative u)
      (∑ j, (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).smulRight (Hs.realRepresentative (spatialD s j u) x)) x := by
  have hd := (Hs.realRepresentative_contDiff (k := 1) (by simpa using hs) u).differentiable
    (by simp) x
  have he (v : Eucl d) : (∑ j, v j • axis j) = v := by
    ext j
    simp [axis, Pi.single_apply]
  suffices heq : (∑ j, (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).smulRight
      (Hs.realRepresentative (spatialD s j u) x)) = fderiv ℝ (Hs.realRepresentative u) x by
    rw [heq]
    exact hd.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ← representative_spatialD hs]
  have hh := congrArg (⇑(fderiv ℝ (Hs.realRepresentative u) x)) (he v)
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh

/-- The order s representative is jointly Cᵏ for every k below the
embedding threshold. The time variable is restricted to the closed slab. -/
theorem representative_joint (hT : 0 < T) (k : ℕ) {s : ℝ} (hs : (k : ℝ) + d/2 < s)
    {u : ℝ → H d q s} (hu : ContDiffOn ℝ ∞ u (Icc 0 T)) :
    ContDiffOn ℝ k (fun p : Point d => Hs.realRepresentative (u p.1) p.2) (slab T) := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact representative_continuous (by simpa using hs) hu.continuousOn
  | succ k ih =>
    obtain ⟨r,rfl⟩ : ∃ r : ℝ, s = r + 1 := ⟨s - 1, by ring⟩
    rw [Nat.cast_succ] at hs
    have hr : (k : ℝ) + d/2 < r := by linarith
    have hr' : 1 + (d : ℝ)/2 < r + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
    have hs' : (d : ℝ)/2 < r+1 := by linarith
    let A (p : Point d) := Hs.realRepresentative (derivWithin u (Icc 0 T) p.1) p.2
    let B (p : Point d) :=
      ∑ j, (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).smulRight (Hs.realRepresentative (spatialD r j (u p.1)) p.2)
    have hA : ContDiffOn ℝ k A (slab T) :=
      ih (s := r+1) (by linarith) (hu.derivWithin (uniqueDiffOn_Icc hT) (by simp))
    have hB : ContDiffOn ℝ k B (slab T) := by
      unfold B
      refine ContDiffOn.sum (s := Finset.univ) (fun j _ => ?_)
      have hsp : ContDiffOn ℝ ∞ (fun t => spatialD r j (u t)) (Icc 0 T) :=
        (spatialD (q := q) r j).contDiff.comp_contDiffOn hu
      have hh := ih (s := r) (u := fun t => spatialD r j (u t)) hr hsp
      exact ((ContinuousLinearMap.smulRightL ℝ (Eucl d) (Eucl q))
        (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ)).contDiff.comp_contDiffOn
        hh
    refine slab_partials hT (representative_continuous hs' hu.continuousOn)
      hA hB ?_ (fun p _ => spatial_differential hr' (u p.1) p.2)
    intro p hp
    let P : H d q (r+1) →L[ℝ] Eucl q :=
      (BoundedContinuousFunction.evalCLM ℝ p.2).comp (representativeMap hs')
    exact P.hasFDerivAt.comp_hasDerivWithinAt p.1
      ((hu.differentiableOn (by simp)) p.1 hp).hasDerivWithinAt

end Curvature.Wave
