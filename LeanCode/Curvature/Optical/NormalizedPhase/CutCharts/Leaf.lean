import Curvature.Optical.NormalizedPhase.CutCharts.Slab
import Curvature.Optical.NormalizedPhase.SliceRiemannian

/-!
# Spatial leaf charts of a normalized phase

Lemma `st:fd119-1:cut-charts`, the leaf charts. At every time t of J the map
`(v,y) ↦ Φ_t⁻¹(v,y)` is a diffeomorphism of `ℝ × ℝ²` onto the slice with
`U(t,Φ_t⁻¹(v,y),ω) = v`, and the pulled back metric lies between ½ and 2 times the Euclidean
one. This is stated on the Riemannian manifold `(ℝ³,g(t))` and for the leaf of the clock in
the product manifold, on which the metric is the restriction of the spacetime metric.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space)
open NormalData (Event Family Ψ)
open Heat.Plane (X)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model
local notation "𝓑" => 𝓘(ℝ,ℝ × X)

variable {θ : Sphere} {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}
    {Θ : ℝ × PhaseSpace θ → Space} {a : AngularBasis θ} {r s t : ℝ}
    (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ)

include hΘ

/-- The leaf chart on the Riemannian slice `(ℝ³,g(t))`. -/
theorem leaf_chart (a : AngularBasis θ) (hJ : Icc r s ⊆ I) (hb : SliceComparable P Θ r s)
    (ht : t ∈ Icc r s) : ∃ e : (ℝ × X) ≃ₘ[ℝ] Space, (∀ z, e z = Θ (t,label a z)) ∧
      (∀ z, U (t,e z,θ) = z.1) ∧ ∀ z w : ℝ × X,
        (2:ℝ)⁻¹ * (w.1^2 + ‖w.2‖^2) ≤ P.h (t,e z) (fderiv ℝ e z w) (fderiv ℝ e z w) ∧
          P.h (t,e z) (fderiv ℝ e z w) (fderiv ℝ e z w) ≤ 2 * (w.1^2 + ‖w.2‖^2) := by
  obtain ⟨e,he,-⟩ := cut_slice a hΘ (hJ ht)
  have hf : ⇑e = fun z => cut Θ a (t,z) := funext he
  refine ⟨e,he,fun z => ?_,fun z w => ?_⟩
  · rw [he]
    exact cut_value a hΘ (hJ ht) z
  · rw [hf,← one_div]
    exact cut_bounds a hΘ (hJ ht) (hb t ht) z w

/-- The leaf chart in the product manifold. -/
def Product.leaf (P : Product τ m I) (Θ : ℝ × PhaseSpace θ → Space) (a : AngularBasis θ) (t : ℝ)
    (z : ℝ × X) : P.domain × Space := (P.point t,cut Θ a (t,z))

theorem leaf_smooth (ht : t ∈ I) : ContMDiff 𝓑 A ∞ (P.leaf Θ a t) :=
  contMDiff_const.prodMk ((cut_smooth a hΘ).spatial ht).contMDiff

theorem leaf_embedding (ht : t ∈ I) : Topology.IsEmbedding (P.leaf Θ a t) := by
  obtain ⟨e,he,-⟩ := cut_slice a hΘ ht
  have hf : P.leaf Θ a t = slice (P.point t) ∘ e :=
    funext fun z => congrArg (Prod.mk (P.point t)) (he z).symm
  rw [hf]
  exact (slice_embedding _).comp e.toHomeomorph.isEmbedding

/-- The leaf chart is onto the leaf of the clock. -/
theorem leaf_range (ht : t ∈ I) : range (P.leaf Θ a t) = {q | P.clock q = t} := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact P.point_val ht
  · intro hq
    refine ⟨(label a).symm (Ψ U t θ q.2),Prod.ext (Subtype.ext ?_) (cut_labels a hΘ ht q.2)⟩
    exact (P.point_val ht).trans hq.symm

theorem leaf_value (ht : t ∈ I) (z : ℝ × X) : P.lift U (P.leaf Θ a t z,θ) = z.1 := by
  change U ((P.point t).val,cut Θ a (t,z),θ) = z.1
  rw [P.point_val ht]
  exact cut_value a hΘ ht z

theorem leaf_deriv (ht : t ∈ I) (z w : ℝ × X) :
    dι (P.leaf Θ a t z) (mfderiv 𝓑 A (P.leaf Θ a t) z w) =
      (0,fderiv ℝ (fun z => cut Θ a (t,z)) z w) := by
  have h := mfderiv_comp z (incl_smooth.mdifferentiable (by simp) (P.leaf Θ a t z))
    ((leaf_smooth hΘ ht).mdifferentiable (by simp) z)
  have he : incl ∘ P.leaf Θ a t = fun z => (t,cut Θ a (t,z)) :=
    funext fun z => Prod.ext (P.point_val ht) rfl
  have hd := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk
    (((cut_smooth a hΘ).spatial ht).differentiable (by simp) z).hasFDerivAt
  rw [he,mfderiv_eq_fderiv,hd.fderiv] at h
  exact (DFunLike.congr_fun h w).symm

theorem leaf_bounds (hJ : Icc r s ⊆ I) (hb : SliceComparable P Θ r s) (ht : t ∈ Icc r s)
    (z w : ℝ × X) :
    (2:ℝ)⁻¹ * (w.1^2 + ‖w.2‖^2) ≤ P.field (P.leaf Θ a t z)
        (mfderiv 𝓑 A (P.leaf Θ a t) z w) (mfderiv 𝓑 A (P.leaf Θ a t) z w) ∧
      P.field (P.leaf Θ a t z) (mfderiv 𝓑 A (P.leaf Θ a t) z w)
        (mfderiv 𝓑 A (P.leaf Θ a t) z w) ≤ 2 * (w.1^2 + ‖w.2‖^2) := by
  have hp : incl (P.leaf Θ a t z) = (t,cut Θ a (t,z)) := Prod.ext (P.point_val (hJ ht)) rfl
  rw [Product.field_apply,leaf_deriv hΘ (hJ ht),hp,P.slice_pair,← one_div]
  exact cut_bounds a hΘ (hJ ht) (hb t ht) z w

end Curvature.Optical.NormalizedPhase
