import Curvature.Optical.ShortNull.Corestrict
import Curvature.Optical.ShortNull.Half.Transition

/-!
# Surface charts

Definition `st:short-null:setting` (3). A surface chart is a smooth embedding of the plane
with the given image, for which the pulled back metric is comparable to the Euclidean one.
The ambient manifold can be a Riemannian slice or the whole spacetime, since both induce
the same metric on a surface in the slice. Two charts of one surface differ by an isometry
of their planes. The induced area is that of every realization as a Riemannian surface.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (Comparable X)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

local notation "𝓟" => 𝓘(ℝ,X)

/-- A surface chart of constant `C` for the embedded surface `P`. -/
structure SurfaceChart (I : ModelWithCorners ℝ E H) [IsManifold I ∞ N]
    (g : BilinearField I N) (P : Set N) (C : ℝ) where
  map : X → N
  metric : SmoothMetric I g
  one_le : 1 ≤ C
  smooth : ContMDiff 𝓟 I ∞ map
  embedding : Topology.IsEmbedding map
  range_eq : range map = P
  bounds : ∀ y v : X,
    C⁻¹ * ‖v‖^2 ≤ g (map y) (mfderiv 𝓟 I map y v) (mfderiv 𝓟 I map y v) ∧
      g (map y) (mfderiv 𝓟 I map y v) (mfderiv 𝓟 I map y v) ≤ C * ‖v‖^2

namespace SurfaceChart

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ N] {g : BilinearField I N} {P : Set N}
    {C C₁ C₂ : ℝ} (S : SurfaceChart I g P C) (S₁ : SurfaceChart I g P C₁)
    (S₂ : SurfaceChart I g P C₂)

/-- The plane with the pulled back metric `h_y(u,v) = g(Dψ_y u,Dψ_y v)`. -/
def plane : Comparable C where
  one_le := S.one_le
  g y := pullForm (mfderiv 𝓟 I S.map y) (g (S.map y))
  smooth := by
    have h := pull_smooth S.metric uniqueDiffOn_univ (contMDiffOn_univ.mpr S.smooth)
    rw [contDiffOn_univ] at h
    simpa only [mfderivWithin_univ] using h
  symm _ _ _ := S.metric.symm _ _ _
  bounds := S.bounds

theorem plane_apply (y u v : X) :
    S.plane.g y u v = g (S.map y) (mfderiv 𝓟 I S.map y u) (mfderiv 𝓟 I S.map y v) := rfl

theorem mem (y : X) : S.map y ∈ P := S.range_eq.subset (mem_range_self y)

theorem immersion (y : X) : Function.Injective (mfderiv 𝓟 I S.map y) := by
  intro u v h
  by_contra hne
  have hz : mfderiv 𝓟 I S.map y (u - v) = 0 := by rw [map_sub,h,sub_self]
  have hp := S.plane.positive y (u - v) (sub_ne_zero.mpr hne)
  rw [S.plane_apply,hz,map_zero] at hp
  exact lt_irrefl _ hp

theorem exists_transition : ∃ φ : Diffeomorph 𝓟 𝓟 X X ∞, ∀ x, S₂.map (φ x) = S₁.map x :=
  exists_reparam S₁.smooth S₁.embedding S₁.immersion S₂.smooth S₂.embedding S₂.immersion
    (S₁.range_eq.trans S₂.range_eq.symm)

/-- The transition `ψ₂⁻¹ ∘ ψ₁` between two charts of the same surface. -/
def transition : PlaneIso S₁.plane S₂.plane where
  map := (S₁.exists_transition S₂).choose
  isometry x u v := by
    let φ := (S₁.exists_transition S₂).choose
    have he : S₂.map ∘ φ = S₁.map := funext (S₁.exists_transition S₂).choose_spec
    have hd : mfderiv 𝓟 I (S₂.map ∘ φ) x = (mfderiv 𝓟 I S₂.map (φ x)).comp (mfderiv 𝓟 𝓟 φ x) :=
      mfderiv_comp x (S₂.smooth.mdifferentiable (by simp) _)
        (φ.contMDiff.mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv] at hd
    have h (w : X) : (mfderiv 𝓟 I (S₂.map ∘ φ) x w : TangentSpace I (S₂.map (φ x))) =
        mfderiv 𝓟 I S₂.map (φ x) (fderiv ℝ φ x w) := DFunLike.congr_fun hd w
    change g (S₁.map x) (mfderiv 𝓟 I S₁.map x u) (mfderiv 𝓟 I S₁.map x v) =
      g (S₂.map (φ x)) (mfderiv 𝓟 I S₂.map (φ x) (fderiv ℝ φ x u))
        (mfderiv 𝓟 I S₂.map (φ x) (fderiv ℝ φ x v))
    rw [← h,← h,← he]
    rfl

theorem transition_apply (x : X) : S₂.map ((S₁.transition S₂).map x) = S₁.map x :=
  (S₁.exists_transition S₂).choose_spec x

theorem transition_comp : S₂.map ∘ (S₁.transition S₂).map = S₁.map :=
  funext (S₁.transition_apply S₂)

/-- The density lies in `[C⁻¹,C]`, the length distance is complete and comparable
to the Euclidean one, and the area of the whole surface is infinite. -/
theorem geometry : (∀ y, S.plane.ρ y ∈ Icc C⁻¹ C) ∧
    (∀ x y : X, (√C)⁻¹ * ‖x - y‖ ≤ S.plane.riemannian.dist x y ∧
      S.plane.riemannian.dist x y ≤ √C * ‖x - y‖) ∧
    @CompleteSpace X S.plane.riemannian.metric.toUniformSpace ∧ S.plane.μ univ = ⊤ :=
  ⟨S.plane.density,S.plane.distance.1,S.plane.distance.2.2,S.plane.infinite⟩

end SurfaceChart
end Curvature.Optical.ShortNull
