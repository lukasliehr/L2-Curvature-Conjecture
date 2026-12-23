import Curvature.Geometry.NormalLapse.Cut
import Curvature.Geometry.NormalLapse.LeafLabels
import Curvature.Measure.Coarea.SlabDivergence.Cut
import Curvature.Optical.SignedPhase.Basic

/-!
# Restriction of fixed signed optical phase data

Definition `st:fm145-1:fixed-phase`, the restriction to `[r,s] ⊆ J` with `r < s`. The slab is the
time cut with its charts at the new faces, the product map is `(τ,p) ↦ 𝒫(τ,𝒫_r⁻¹(p))` on
`[r,s] × Σ_r`, and the slice maps and all bounds are inherited with the same number `K`.
-/

open Filter Set Module Manifold IsManifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedPhase

open Angular (Sphere planeAt)
open Dispersive (angularD Target)
open Harmonic (X)
open TimeCut (Cut Structure)

local notation "R₄" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)]
    [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {F : ℝ × N → M} {σ : ℝ}
    {u : M × Sphere → ℝ} {t₀ t₁ K : ℝ}
    (h : FixedPhase (V := X) I g J t P j o F σ u t₀ t₁ K)

/-- The map `𝒫_r⁻¹` from the slice at the time `r` to the labels. -/
def labels (r : J) : P r ≃ₘ^∞⟮S,S⟯ N :=
  Classical.choose (h.product.exists_labels h.slab.toTemporalSlab r)

theorem labels_spec (r : J) (p : P r) : F (r.val,h.labels r p) = j r p :=
  Classical.choose_spec (h.product.exists_labels h.slab.toTemporalSlab r) p

variable {r s : ℝ} (hrs : r < s)
    (hK : (Time.Domain.closedInterval hrs).carrier ⊆ J.carrier)

/-- The first time of the restricted slab. -/
def first (hrs : r < s) (hK : (Time.Domain.closedInterval hrs).carrier ⊆ J.carrier) : J :=
  ⟨r,hK (left_mem_Icc.mpr hrs.le)⟩

/-- The product map `(τ,p) ↦ 𝒫(τ,𝒫_r⁻¹(p))` of the restricted slab. -/
def restrictMap (z : ℝ × P (first hrs hK)) : Cut t (Time.Domain.closedInterval hrs) :=
  h.product.cutMap hK (z.1,h.labels (first hrs hK) z.2)

theorem restrictMap_val {τ : ℝ} (hτ : τ ∈ Icc r s) (p : P (first hrs hK)) :
    (h.restrictMap hrs hK (τ,p)).val = F (τ,h.labels (first hrs hK) p) :=
  h.product.cutMap_val hK hτ _

/-- At the first time the restricted product map is the inclusion of the slice. -/
theorem restrictMap_first (p : P (first hrs hK)) :
    (h.restrictMap hrs hK (r,p)).val = j (first hrs hK) p :=
  (h.restrictMap_val hrs hK (left_mem_Icc.mpr hrs.le) p).trans (h.labels_spec _ p)

variable (C : Structure I t (Time.Domain.closedInterval hrs))

include h hK in
omit [IsManifold 𝓘(ℝ,X) ∞ N] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] in
/-- The phase on the restricted slab. -/
theorem restrict_phase : letI := C.charts
    Strichartz.Phase R₄ (C.metric g) (t ∘ Subtype.val) σ
      (fun w : Cut t (Time.Domain.closedInterval hrs) × Sphere => u (w.1.val,w.2)) := by
  letI := C.charts
  letI := C.manifold
  have ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t :=
    (Coarea.scalar_contMDiff h.slab.smooth_clock).of_le (by simp)
  have hd (θ : Sphere) : MDifferentiable I 𝓘(ℝ,ℝ) (fun q => u (q,θ)) :=
    (h.phase.smooth.fixed θ).mdifferentiable
  have hs (p : Cut t (Time.Domain.closedInterval hrs)) (θ : Sphere) :
      Coarea.slope R₄ (C.metric g) (t ∘ Subtype.val) (fun q => u (q.val,θ)) p =
        Coarea.slope I g t (fun q => u (q,θ)) p.val := C.slope h.slab.metric ht (hd θ) p
  refine Strichartz.Phase.of_equation (h.slab.toTemporalSlab.cut hK C)
    (h.phase.smooth.comp_first C.extensions) h.phase.sign (fun p θ => ?_) fun p θ => ?_
  · rw [hs]
    exact h.phase.positive _ θ
  · rw [hs]
    refine (C.scalar_deriv (hd θ) p _).trans ?_
    refine (congrArg (mvfderiv I (fun q => u (q,θ)) p.val) (C.normal h.slab.metric ht p)).trans ?_
    exact h.phase.equation h.slab.toTemporalSlab p.val θ

omit [IsManifold 𝓘(ℝ,X) ∞ N] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] in
theorem restrict_b (p : Cut t (Time.Domain.closedInterval hrs)) (θ : Sphere) :
    letI := C.charts
    (h.restrict_phase hrs hK C).b p θ = h.phase.b p.val θ := by
  letI := C.charts
  exact congrArg _ (C.slope h.slab.metric
    ((Coarea.scalar_contMDiff h.slab.smooth_clock).of_le (by simp))
    (h.phase.smooth.fixed θ).mdifferentiable p)

omit [IsManifold 𝓘(ℝ,X) ∞ N] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] in
theorem restrict_N (p : Cut t (Time.Domain.closedInterval hrs)) (θ : Sphere) :
    letI := C.charts
    mfderiv R₄ I Subtype.val p ((h.restrict_phase hrs hK C).N p θ) = h.phase.N p.val θ := by
  letI := C.charts
  rw [Strichartz.Phase.N,map_smul,h.restrict_b hrs hK C]
  exact congrArg (h.phase.b p.val θ • ·) (C.slice_gradient h.slab.metric
    ((Coarea.scalar_contMDiff h.slab.smooth_clock).of_le (by simp))
    (h.phase.smooth.fixed θ).mdifferentiable p)

omit [IsManifold 𝓘(ℝ,X) ∞ N] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] in
theorem restrict_dN (p : Cut t (Time.Domain.closedInterval hrs)) (θ : Sphere) (ζ : planeAt θ) :
    letI := C.charts
    mfderiv R₄ I Subtype.val p
      (angularD (F := EuclideanSpace ℝ (Fin 4)) ((h.restrict_phase hrs hK C).N p) θ ζ) =
        angularD (F := E) (h.phase.N p.val) θ ζ := by
  letI := C.charts
  obtain ⟨L,hL⟩ := C.invertible p
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 4) := L.symm.toContinuousLinearMap
  let f : Sphere → E := h.phase.N p.val
  have he : ((h.restrict_phase hrs hK C).N p : Sphere → EuclideanSpace ℝ (Fin 4)) = A ∘ f :=
    funext fun θ => by
      have hn := h.restrict_N hrs hK C p θ
      rw [← hL] at hn
      exact (L.symm_apply_eq.mpr hn.symm).symm
  have hc := Dispersive.angularD_comp (A := A) A.differentiableAt
    ((h.N_angle p.val θ).mdifferentiableAt (by simp)) ζ
  rw [ContinuousLinearMap.fderiv] at hc
  have hh : angularD (F := EuclideanSpace ℝ (Fin 4)) ((h.restrict_phase hrs hK C).N p) θ ζ =
      A (angularD f θ ζ) :=
    (congrArg (fun q : Sphere → EuclideanSpace ℝ (Fin 4) => angularD q θ ζ) he).trans hc
  rw [← hL,hh]
  exact L.apply_symm_apply _

/-- The restriction of fixed signed optical phase data to `[r,s]` with the same number `K`. -/
theorem restrict : letI := C.charts
    letI := C.manifold
    FixedPhase (V := X) R₄ (C.metric g) (Time.Domain.closedInterval hrs) (t ∘ Subtype.val)
      (fun τ => P ((Time.Domain.closedInterval hrs).inclusion hK τ))
      (h.slab.toTemporalSlab.cutLevel hK) (h.slab.toTemporalSlab.cut hK C).orientation
      (h.restrictMap hrs hK) σ (fun w => u (w.1.val,w.2)) r s K := by
  letI := C.charts
  letI := C.manifold
  have ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t :=
    (Coarea.scalar_contMDiff h.slab.smooth_clock).of_le (by simp)
  let A := h.slab.toTemporalSlab.cut hK C
  refine
    { slab := ⟨A,C.atlas,h.slab.smooth_clock.comp C.extensions,?_,A.negative_gradient_future⟩
      lt := hrs
      short := ?_
      interval := rfl
      lapse_mem := fun p => ?_
      product := (h.product.cut hK C).relabel (h.labels (first hrs hK))
      phase := h.restrict_phase hrs hK C
      charts := fun τ θ => h.charts ((Time.Domain.closedInterval hrs).inclusion hK τ) θ
      one_le := h.one_le
      null_lapse := fun p θ => ?_
      angular := fun p θ => ?_
      gram := fun p θ ζ => ?_ }
  · refine Subset.antisymm (range_subset_iff.mpr fun p => p.property) fun τ hτ => ?_
    obtain ⟨p,hp⟩ : τ ∈ range t := h.slab.onto ▸ hK hτ
    exact ⟨⟨p,by rw [mem_preimage,hp]; exact hτ⟩,hp⟩
  · have h₁ : r ∈ Icc t₀ t₁ := h.interval ▸ hK (left_mem_Icc.mpr hrs.le)
    have h₂ : s ∈ Icc t₀ t₁ := h.interval ▸ hK (right_mem_Icc.mpr hrs.le)
    linarith [h.short,h₁.1,h₂.2]
  · rw [C.lapse h.slab.metric ht]
    exact h.lapse_mem p.val
  · rw [h.restrict_b hrs hK C]
    exact h.null_lapse p.val θ
  · rw [show (h.restrict_phase hrs hK C).b p = h.phase.b p.val from
      funext fun θ => h.restrict_b hrs hK C p θ]
    exact h.angular p.val θ
  · have hd := h.restrict_dN hrs hK C p θ ζ
    rw [C.metric_apply,hd]
    exact h.gram p.val θ ζ

end Curvature.Optical.FixedPhase
