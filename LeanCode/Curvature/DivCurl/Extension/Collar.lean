import Curvature.DivCurl.Vacuum.Regular
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straightening a hypersurface inside an open metric extension

Lemma 135.7 (`st:fm206-1:boundary-geometry`). The transverse coordinate
moves in the given normal direction in ambient coordinates. At height
zero the differential consists of the tangential columns and that
normal. This produces the local diffeomorphism used to represent the
hypersurface by a linear inclusion.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.DivCurl.Collar
open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f n : E → F} {x : E}

def map (f n : E → F) (z : E × ℝ) : F := f z.1 + z.2 • n z.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem map_zero (f n : E → F) (x : E) : map f n (x, 0) = f x := by simp [map]

theorem smooth {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hn : ContDiffOn ℝ ∞ n U) :
    ContDiffOn ℝ ∞ (map f n) (Prod.fst ⁻¹' U) :=
  (hf.comp contDiffOn_fst Subset.rfl).add
    (contDiffOn_snd.smul (hn.comp contDiffOn_fst Subset.rfl))

theorem deriv_zero (hf : DifferentiableAt ℝ f x) (hn : DifferentiableAt ℝ n x)
    (u : E) (t : ℝ) :
    fderiv ℝ (map f n) (x, 0) (u, t) = fderiv ℝ f x u + t • n x := by
  have hf' := hf.hasFDerivAt.comp (f := Prod.fst) (x, (0 : ℝ)) hasFDerivAt_fst
  have hn' := hn.hasFDerivAt.comp (f := Prod.fst) (x, (0 : ℝ)) hasFDerivAt_fst
  have hd := hf'.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ)))).smul hn')
  change HasFDerivAt (map f n) _ _ at hd
  rw [hd.fderiv]
  simp

/-- The tangential derivative of the transformed normal is computed
using the Hessian term in the connection transformation rule. -/
theorem transverse_along [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {B : E × ℝ → Form (E × ℝ)} {G : F → Form F} {O : Set (E × ℝ)} {V : Set F}
    (P : MetricPullbackOn (map f n) B G O O V)
    (hx : (x, (0 : ℝ)) ∈ O) (u : E) :
    fderiv ℝ (map f n) (x, 0) (christoffel B (x, 0) (u, 0) (0, 1)) =
      MaximalVacuum.normalD G f n x u := by
  let L : Lin E (E × ℝ) := ContinuousLinearMap.inl ℝ E ℝ
  have hh (y : E) (hy : (y, (0 : ℝ)) ∈ O) :
      fderiv ℝ (map f n) (y, 0) (0, 1) = n y := by
    let l : ℝ → E × ℝ := fun t => (y, t)
    have hl : HasDerivAt l (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hd := ((P.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hl
    have hu : HasDerivAt (map f n ∘ l) (n y) 0 := by
      simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (n y)).const_add (f y))
    exact hd.unique hu
  have he : (fun y => fderiv ℝ (map f n) (L y) (0, 1)) =ᶠ[𝓝 x] n :=
    eventuallyEq_of_mem (L.continuous.continuousAt.preimage_mem_nhds
      (P.source.isOpen.mem_nhds hx)) fun y hy => hh y hy
  have hd := P.along_change (f := L) (A := fun _ => (0, 1)) hx L.differentiableAt
    (differentiableAt_const _) he u
  have hf : map f n ∘ L = f := funext (map_zero f n)
  have hc := (((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt.comp x
    (L.hasFDerivAt (x := x))).fderiv
  rw [hf] at hc
  change fderiv ℝ (map f n) (x, 0) (_ + christoffel B (x, 0) _ _) = _ at hd
  rw [fderiv_const_apply, zero_apply, zero_add, L.fderiv, show L x = (x, (0 : ℝ)) from rfl,
    map_zero] at hd
  rw [MaximalVacuum.normalD, hc]
  exact hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Metric coefficients in the new ambient coordinates. -/
def pulled (φ : E → F) (G : F → Form F) (z : E) : Form E :=
  pullForm (fderiv ℝ φ z) (G (φ z))

omit [FiniteDimensional ℝ F] in
theorem pullback_on {G : F → Form F} {φ : E → F} {U : Set E} {V : Set F}
    (hdim : finrank ℝ E = finrank ℝ F) (hG : IsMetricOn G V)
    (ho : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hm : MapsTo φ U V)
    (hi : ∀ y ∈ U, (fderiv ℝ φ y).IsInvertible) :
    MetricPullbackOn φ (pulled φ G) G U U V := by
  have hd := hφ.fderiv_of_isOpen ho (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hg := hG.smooth.comp hφ hm
  have hs : ContDiffOn ℝ ∞ (pulled φ G) U := by
    apply (Atlas.smooth_entries_iff (finBasis ℝ E)).mp
    intro i j
    exact (hg.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply
      (hd.clm_apply contDiffOn_const)
  have hsymm (y : E) (hy : y ∈ U) (u v : E) :
      pulled φ G y u v = pulled φ G y v u := hG.symm _ (hm hy) _ _
  have hinv (y : E) (hy : y ∈ U) : (pulled φ G y).IsInvertible := by
    apply Form.invertible_of_injective
    intro u v huv
    apply (hi y hy).injective
    apply (hG.invertible _ (hm hy)).injective
    ext z
    obtain ⟨w, rfl⟩ := (hi y hy).surjective z
    exact DFunLike.congr_fun huv w
  exact ⟨⟨ho, hs, hsymm, hinv⟩, hG, hφ, ho.uniqueDiffOn, Subset.rfl, hm, hdim,
    fun _ _ _ _ => rfl⟩

/-- Shrink to one open coordinate neighbourhood on which the pullback is
nondegenerate and the map has a smooth inverse. -/
theorem local_pullback {G : F → Form F} {φ : E → F} {U : Set E} {V : Set F}
    (hdim : finrank ℝ E = finrank ℝ F) (hG : IsMetricOn G V)
    (ho : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) (hv : φ x ∈ V)
    (hi : Function.Injective (fderiv ℝ φ x)) :
    ∃ e : OpenPartialHomeomorph E F, ⇑e = φ ∧ x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      MetricPullbackOn φ (pulled φ G) G e.source e.source V := by
  letI := FiniteDimensional.complete ℝ E
  let D := fderiv ℝ φ
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D x).toLinearMap) hdim).mp hi
  let L := (LinearEquiv.ofBijective (D x).toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  let A := U ∩ φ ⁻¹' V
  have ha : IsOpen A := hφ.continuousOn.isOpen_inter_preimage ho hG.isOpen
  let B := A ∩ D ⁻¹' {L | L.IsInvertible}
  have hb : IsOpen B := ((hφ.continuousOn_fderiv_of_isOpen ho (by simp)).mono
    (show A ⊆ U from inter_subset_left)).isOpen_inter_preimage ha ContinuousLinearEquiv.isOpen
  have hm : x ∈ B := ⟨⟨hx, hv⟩, L, rfl⟩
  have hB := hφ.mono (show B ⊆ U from inter_subset_left.trans inter_subset_left)
  obtain ⟨e, he, hx', heB, he', hi'⟩ := smoothLocalInverse hb hm hB (by simp) (L := L) rfl
  refine ⟨e, he, hx', fun y hy => (heB hy).1.1, hi', ?_⟩
  exact pullback_on hdim hG e.open_source (he ▸ he') (fun _ hy => (heB hy).1.2)
    (fun _ hy => (heB hy).2)

end Curvature.DivCurl.Collar
