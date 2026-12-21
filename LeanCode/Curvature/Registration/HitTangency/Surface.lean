import Curvature.Registration.HitTangency.Graph

/-!
# A full spacelike leaf expressed as a direct graph

For `st:P0-match:causal:local`, the ambient coordinate map need not
be a chart chosen by the manifold instance. Its pulled back metric
suffices. The graph parameter is nonsingular because its projection
onto the spatial coordinates is the identity.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.HitTangency

open Harmonic (X)
open Sobolev (axis)
open Einstein (spacetime point)
open Graph (MetricField directE directH)

local notation "Y" => Einstein.X
local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X N] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold S ∞ N] [IsManifold R ∞ M]
    {g : BilinearField R M} {j : N → M}
    {T : ∀ p : N, TangentSpace R (j p)} {o : DivCurl.TimeOrientation R g}

structure Surface (h : Hypersurface.Spacelike (E := X) g j T o)
    (G : MetricField) (f : X → ℝ) (x : X) where
  ψ : X → N
  a : M
  A : MetricField
  V : Set Y
  φ : Y → Y
  U : Set Y
  mem : graph f x ∈ U
  pull : Chart.MetricPullbackOn φ G A U U V
  rep : MetricRepresentative R g a (j (ψ x)) A V
  regular : ∀ᶠ y in 𝓝 x, MDifferentiableAt S S ψ y
  heights : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
  position : extChartAt R a ∘ j ∘ ψ =ᶠ[𝓝 x] φ ∘ graph f

namespace Surface

variable {h : Hypersurface.Spacelike (E := X) g j T o}
    {G : MetricField} {f : X → ℝ} {x : X} (C : Surface h G f x)

def location : X → Y := extChartAt R C.a ∘ j ∘ C.ψ
def unitNormal (y : X) : Y := chartD R C.a (j (C.ψ y)) (T (C.ψ y))
def dir (i : Fin 3) : TangentSpace S (C.ψ x) := mfderiv S S C.ψ x (axis i)

omit [IsManifold S ∞ N] in
include C in
theorem height : ContDiffAt ℝ ∞ f x := C.heights.self_of_nhds

omit [IsManifold S ∞ N] in
theorem location_eq : C.location x = C.φ (graph f x) := C.position.eq_of_nhds

omit [IsManifold S ∞ N] in
theorem derivative (v : X) :
    fderiv ℝ C.location x v = fderiv ℝ C.φ (graph f x)
      (spacetime (fderiv ℝ f x v,v)) := by
  rw [location,C.position.fderiv_eq (𝕜 := ℝ),fderiv_comp _
    ((C.pull.contDiffAt C.mem).differentiableAt (by simp))
    ((graph_smooth C.height).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,graph_derivative C.height]

omit [IsManifold S ∞ N] in
theorem tangent (i : Fin 3) :
    chartD R C.a (j (C.ψ x)) (mfderiv S R j (C.ψ x) (C.dir i)) =
      pushed C.φ f i x :=
  (h.position_deriv C.regular.self_of_nhds C.rep.source (axis i)).symm.trans (C.derivative _)

theorem bijective : Function.Bijective (mfderiv S S C.ψ x) := by
  let L := mfderiv S S C.ψ x
  have hi : Function.Injective L := by
    intro u v huv
    have H (w : X) := (C.derivative w).symm.trans
      (h.position_deriv C.regular.self_of_nhds C.rep.source w)
    have he := (H u).trans ((congrArg (fun w => chartD R C.a (j (C.ψ x))
      (mfderiv S R j (C.ψ x) w)) huv).trans (H v).symm)
    exact congrArg Prod.snd (spacetime.injective (C.pull.injective C.mem he))
  letI := tangent_finite S x
  letI := tangent_finite S (C.ψ x)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by rw [tangent_finrank,tangent_finrank])).mp hi⟩

def basis : Basis (Fin 3) ℝ (TangentSpace S (C.ψ x)) :=
  Initial.basis.map (LinearEquiv.ofBijective (mfderiv S S C.ψ x).toLinearMap C.bijective)

theorem basis_dir (i : Fin 3) : C.basis i = C.dir i := by
  rw [basis,Basis.map_apply]
  change mfderiv S S C.ψ x (Initial.basis i) = _
  simp [dir,Initial.basis,axis]

theorem induced (i k : Fin 3) :
    h.spatial.flat (C.ψ x) (C.basis i) (C.basis k) = directH G x (f x) (fderiv ℝ f x) i k := by
  rw [SmoothMetric.flat_apply,C.basis_dir,C.basis_dir,inducedField_apply,
    ← C.rep.eval C.rep.source C.rep.mem,C.tangent,C.tangent]
  have hx : extChartAt R C.a (j (C.ψ x)) = C.φ (graph f x) := C.location_eq
  rw [hx,pushed,pushed,← C.pull.metric _ C.mem]
  rfl

include C in
theorem positive : (directH G x (f x) (fderiv ℝ f x)).PosDef := by
  have he : directH G x (f x) (fderiv ℝ f x) =
      (inducedField S R j g (C.ψ x)).toBilinForm.toMatrix C.basis := by
    ext i k
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact (C.induced i k).symm
  rw [he]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.ext fun i k => by
      rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
      exact h.spatial.symm _ _ _
  · intro y hy
    rw [star_trivial,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact h.positive _ _ ((map_ne_zero_iff _ C.basis.equivFun.symm.injective).mpr hy)

theorem inverseGram :
    Initial.inverseGram h.spatial C.basis = (directH G x (f x) (fderiv ℝ f x))⁻¹ := by
  unfold Initial.inverseGram
  congr 1
  ext i k
  rw [Matrix.of_apply]
  exact C.induced i k

end Surface
end Curvature.Registration.HitTangency
