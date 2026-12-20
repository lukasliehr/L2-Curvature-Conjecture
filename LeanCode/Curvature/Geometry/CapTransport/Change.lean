import Curvature.Geometry.CapTransport.Arrays

/-!
# Mixed tensor transitions on the original side of a face

Lemma 137.7 (`st:zp-s208:cap-jets`). The extended transition maps
need not be inverse off the given side. Equality of the two array
expressions on that side suffices for equality of their ambient first
derivatives by unique differentiability. The ordinary transformation law
then follows by cancellation of the two connection corrections.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Cap

open Tensor Chart

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {S U V : Set E}
    {x v : E} {c : ℝ → E} {A B : E → Entries ι r s}
    {G H : E → Form E} {φ : E → E}

omit [Fintype ι] [DecidableEq ι] in
theorem curve_jet (hA : SmoothArray A U) (hn : U ∈ 𝓝 x)
    (hc : HasDerivAt c v 0) (he : c 0 = x) :
    MatrixJet (A ∘ c) (A x) (partials A x v) := by
  refine ⟨by simp only [Function.comp_apply, he], fun i j => ?_⟩
  have hd : DifferentiableAt ℝ (fun y => A y i j) (c 0) := by
    rw [he]
    exact ((hA i j).contDiffAt hn).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 hc
  rw [he] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
private theorem partials_from_side (hS : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (hA : SmoothArray A U) (hU : U ∈ 𝓝 x) (hB : SmoothArray B V) (hV : V ∈ 𝓝 x)
    (he : A =ᶠ[𝓝[S] x] B) (v : E) : partials A x v = partials B x v := by
  ext i j
  have he' : (fun y => A y i j) =ᶠ[𝓝[S] x] (fun y => B y i j) :=
    he.mono fun _ hy => congrArg (fun M => M i j) hy
  have hu := ((hA i j).contDiffAt hU).differentiableAt (by simp)
  have hv := ((hB i j).contDiffAt hV).differentiableAt (by simp)
  have h := he'.fderivWithin_eq (𝕜 := ℝ) (he'.eq_of_nhdsWithin hx)
  rw [hu.fderivWithin hS, hv.fderivWithin hS] at h
  exact DFunLike.congr_fun h v

variable [FiniteDimensional ℝ E]

/-- First derivative of a transition Jacobian with both Christoffel terms. -/
theorem transition_jet (b : Basis ι ℝ E) (P : MetricPullbackOn φ G H S U V)
    (hx : x ∈ S) (hc : HasDerivAt c v 0) (he : c 0 = x) :
    let M := frameMatrix b (fderiv ℝ φ x)
    MatrixJet (fun t => frameMatrix b (fderiv ℝ φ (c t))) M
      (M * frameMatrix b (christoffel G x v) -
        frameMatrix b (christoffel H (φ x) (fderiv ℝ φ x v)) * M) := by
  have hd : HasDerivAt ((fderiv ℝ φ) ∘ c) (fderiv ℝ (fderiv ℝ φ) x v) 0 := by
    have hu : DifferentiableAt ℝ (fderiv ℝ φ) (c 0) := by
      rw [he]; exact (P.contDiffAt_fderiv hx).differentiableAt (by simp)
    simpa only [he] using hu.hasFDerivAt.comp_hasDerivAt 0 hc
  have herr : fderiv ℝ (fderiv ℝ φ) x v =
      (fderiv ℝ φ x).comp (christoffel G x v) -
      (christoffel H (φ x) (fderiv ℝ φ x v)).comp (fderiv ℝ φ x) := by
    ext z
    exact eq_sub_of_add_eq (P.christoffel_map hx v z).symm
  dsimp only
  rw [← frameMatrix_comp, ← frameMatrix_comp, ← frameMatrix_sub, ← herr]
  refine ⟨by rw [he], fun i j => ?_⟩
  have h := hd.clm_apply (hasDerivAt_const (0 : ℝ) (b j))
  simp only [ContinuousLinearMap.map_zero, add_zero] at h
  simp only [frameMatrix_apply]
  exact (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

/-- Smooth upper and lower transition on a common open neighbourhood of
the source point. The equality with the new components is only on the side. -/
theorem corrected_change (b : Basis ι ℝ E)
    {S' U' V' : Set E} {ψ : E → E}
    (P : MetricPullbackOn φ G H S U V) (Q : MetricPullbackOn ψ H G S' V' U')
    (hx : x ∈ S) (hy : φ x ∈ S') (h0 : ψ (φ x) = x)
    (hi : ∀ v, fderiv ℝ ψ (φ x) (fderiv ℝ φ x v) = v)
    (hA : SmoothArray A U) (hB : SmoothArray B V')
    (he : B ∘ φ =ᶠ[𝓝[S] x] fun y => Tensor.act (frameMatrix b (fderiv ℝ φ y))
      (frameMatrix b (fderiv ℝ ψ (φ y))) (A y)) (v : E) :
    corrected b H B (φ x) (fderiv ℝ φ x v) =
      Tensor.act (frameMatrix b (fderiv ℝ φ x)) (frameMatrix b (fderiv ℝ ψ (φ x)))
        (corrected b G A x v) := by
  let c (t : ℝ) := x + t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have ec : c 0 = x := by simp [c]
  have hφ := (P.contDiffAt hx).differentiableAt (by simp)
  have hd : HasDerivAt (φ ∘ c) (fderiv ℝ φ x v) 0 := by
    have hf : DifferentiableAt ℝ φ (c 0) := by rwa [ec]
    simpa only [ec] using hf.hasFDerivAt.comp_hasDerivAt 0 hc
  have h₁ := transition_jet b P hx hc ec
  have h₂ := transition_jet b Q hy hd (congrArg φ ec)
  dsimp only at h₁ h₂
  rw [h0, hi] at h₂
  let W := U ∩ φ ⁻¹' V'
  have hu := P.source.isOpen.mem_nhds (P.subset hx)
  have hv := Q.source.isOpen.mem_nhds (Q.subset hy)
  have hw : W ∈ 𝓝 x := inter_mem hu (hφ.continuousAt.preimage_mem_nhds hv)
  have hB' : SmoothArray (B ∘ φ) W := fun i j =>
    (hB i j).comp (P.smooth.mono inter_subset_left) inter_subset_right
  let C := fun y => Tensor.act (frameMatrix b (fderiv ℝ φ y))
    (frameMatrix b (fderiv ℝ ψ (φ y))) (A y)
  have hC : SmoothArray C W :=
    SmoothArray.act (fun i j => (hA i j).mono (show W ⊆ U from inter_subset_left)) b
      ((P.smooth.fderiv_of_isOpen P.source.isOpen (by simp)).mono inter_subset_left)
      ((Q.smooth.fderiv_of_isOpen Q.source.isOpen (by simp)).comp
        (P.smooth.mono inter_subset_left) inter_subset_right)
  have hpartials : partials C x v = partials B (φ x) (fderiv ℝ φ x v) := by
    rw [← partials_from_side (P.unique x hx) hx hB' hw hC hw he]
    ext i j
    have hb := ((hB i j).contDiffAt hv).differentiableAt (by simp)
    exact DFunLike.congr_fun (fderiv_comp x hb hφ) v
  have hJ : MatrixJet (C ∘ c) (B (φ x)) (partials B (φ x) (fderiv ℝ φ x v)) := by
    have h := curve_jet hC hw hc ec
    rw [hpartials, show C x = B (φ x) from (he.eq_of_nhdsWithin hx).symm] at h
    exact h
  exact covar_transition h₁ h₂ (curve_jet hA hu hc ec) hJ (.refl _ _)

end Curvature.Cap
