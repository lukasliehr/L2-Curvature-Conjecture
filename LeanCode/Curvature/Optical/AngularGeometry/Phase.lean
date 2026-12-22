import Curvature.Optical.AngularGeometry.Local
import Curvature.Optical.AngularGeometry.SlabGradient

/-!
# Positive optical phases on a normal product

The phase of `st:fm114-1:geometry`, over the slab `NormalSlab`. The phase is increasing in time,
`Tu = |∇u| > 0`, so that `b = (Tu)⁻¹`, `N = -b∇u`, `L = T + N` and `B = T - N`. The angles form an
open set of a manifold, for instance the unit sphere. In a product chart and a chart of the angles
the phase is a `LocalOptics`, whose first order fields are the fields of the definition.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Atlas (differential)
open Chart (Form Lin)
open ClosedData (coords)
open Slab (Germ side coord)
open NormalSlab (frame mem_patchK coords_mem coord_apply)

/-- A smooth phase on `J × Σ × O` with `Tu = |∇u| > 0` at every point and angle. It has local smooth
extensions at the included endpoints, jointly in the angle. -/
structure PositivePhase {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    (G : Type*) {A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] (O : Set A) where
  isOpen : IsOpen O
  u : ℝ × M × A → ℝ
  smooth : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A, ∀ t ∈ J.carrier,
    ∀ x ∈ χ.source, ∀ θ ∈ ψ.source ∩ O,
      Germ J.carrier (fun z : ℝ × E × G => u (z.1,χ.symm z.2.1,ψ.symm z.2.2)) (t,χ x,ψ θ)
  equation : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ θ ∈ O,
    D.rate p (fun q => u (q.1,q.2,θ)) = D.length p (D.grad p (fun q => u (q.1,q.2,θ)))
  positive : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ θ ∈ O, 0 < D.rate p (fun q => u (q.1,q.2,θ))

namespace PositivePhase

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {χ : OpenPartialHomeomorph M E} {ψ : OpenPartialHomeomorph A G} {p : ℝ × M} {θ : A}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The phase at a fixed angle. -/
def phase (θ : A) (q : ℝ × M) : ℝ := P.u (q.1,q.2,θ)

/-- The slice gradient `∇u`. -/
def gradU (p : ℝ × M) (θ : A) : E := D.grad p (P.phase θ)

/-- The null lapse `b = (Tu)⁻¹`. -/
def b (p : ℝ × M) (θ : A) : ℝ := (D.rate p (P.phase θ))⁻¹

/-- The unit normal `N = -b∇u` of the cuts, a slice vector. -/
def N (p : ℝ × M) (θ : A) : ℝ × E := (0,-(P.b p θ • P.gradU p θ))

/-- The outgoing null generator `L = T + N`. -/
def L (p : ℝ × M) (θ : A) : ℝ × E := D.T p + P.N p θ

/-- The incoming null vector `B = T - N`. -/
def B (p : ℝ × M) (θ : A) : ℝ × E := D.T p - P.N p θ

/-- The phase in a product chart and a chart of the angles. -/
def uIn (χ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph A G) (q : (ℝ × E) × G) : ℝ :=
  P.u (q.1.1,χ.symm q.1.2,ψ.symm q.2)

include P in
theorem open_angles (ψ : OpenPartialHomeomorph A G) : IsOpen (ψ.target ∩ ψ.symm ⁻¹' O) :=
  ψ.isOpen_inter_preimage_symm P.isOpen

theorem b_pos (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : 0 < P.b p θ :=
  inv_pos.mpr (P.positive p hp θ hθ)

theorem rate_eq (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    D.rate p (P.phase θ) = D.length p (P.gradU p θ) := P.equation p hp θ hθ

/-- The eikonal equation `(Tu)² = |∇u|²`. -/
theorem rate_sq (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    D.rate p (P.phase θ)^2 = D.h p.1 p.2 (P.gradU p θ) (P.gradU p θ) := by
  have hs : 0 ≤ D.h p.1 p.2 (P.gradU p θ) (P.gradU p θ) := by
    by_cases h0 : P.gradU p θ = 0
    · rw [h0]
      exact (map_zero (D.h p.1 p.2 0)).ge
    · exact ((D.riemannian p.1 hp).positive p.2 _ h0).le
  rw [P.rate_eq hp hθ,NormalSlab.length]
  exact Real.sq_sqrt hs

theorem smooth_uIn (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) :
    (NormalSlab.patch J χ (P.open_angles ψ)).Smooth (P.uIn χ ψ) := by
  rintro ⟨z,ξ⟩ ⟨hz,hξ⟩
  have hz' := mem_patchK.mp hz
  have h := P.smooth χ hχ ψ hψ z.1 hz'.1 _ (χ.map_target hz'.2) _ ⟨ψ.map_target hξ.1,hξ.2⟩
  rw [χ.right_inv hz'.2,ψ.right_inv hξ.1] at h
  have ha : ContDiffWithinAt ℝ ∞ (fun q : (ℝ × E) × G => (q.1.1,q.1.2,q.2))
      ((NormalSlab.patch J χ (P.open_angles ψ)).R) (z,ξ) :=
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffWithinAt
  exact ContDiffWithinAt.comp (t := side J.carrier (E × G))
    (g := fun z : ℝ × E × G => P.u (z.1,χ.symm z.2.1,ψ.symm z.2.2)) (z,ξ)
    (h.regular ⟨hz'.1,mem_univ _⟩) ha fun q hq => ⟨(mem_patchK.mp hq.1).1,mem_univ _⟩

/-- The phase at a fixed angle is differentiable within the slab in every chart. -/
theorem phase_differentiable (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hθ : θ ∈ ψ.source ∩ O) :
    HasFDerivWithinAt (coord χ (P.phase θ))
      ((NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ))
      (side J.carrier E) (coords χ p) := by
  have hq : (coords χ p,ψ θ) ∈ (NormalSlab.patch J χ (P.open_angles ψ)).R :=
    ⟨mem_patchK.mpr (coords_mem hp hx),ψ.map_source hθ.1,by
      rw [mem_preimage,ψ.left_inv hθ.1]; exact hθ.2⟩
  have h := (P.smooth_uIn hχ hψ).hasD hq
  have he : (fun z => P.uIn χ ψ (z,ψ θ)) = coord χ (P.phase θ) :=
    funext fun z => by simp only [uIn,coord,phase,ψ.left_inv hθ.1]
  rwa [he] at h

theorem mem_chart (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hθ : θ ∈ ψ.source ∩ O) :
    (coords χ p,ψ θ) ∈ (NormalSlab.patch J χ (P.open_angles ψ)).R :=
  ⟨mem_patchK.mpr (coords_mem hp hx),ψ.map_source hθ.1,by
    rw [mem_preimage,ψ.left_inv hθ.1]; exact hθ.2⟩

/-- Every point of the parameter patch comes from a point and an angle. -/
theorem of_chart {q : (ℝ × E) × G} (hq : q ∈ (NormalSlab.patch J χ (P.open_angles ψ)).R) :
    ∃ (p : ℝ × M) (θ : A), p.1 ∈ J.carrier ∧ p.2 ∈ χ.source ∧ θ ∈ ψ.source ∩ O ∧
      q = (coords χ p,ψ θ) := by
  have hz := mem_patchK.mp hq.1
  exact ⟨(q.1.1,χ.symm q.1.2),ψ.symm q.2,hz.1,χ.map_target hz.2,
    ⟨ψ.map_target hq.2.1,hq.2.2⟩,Prod.ext (Prod.ext rfl (χ.right_inv hz.2).symm)
      (ψ.right_inv hq.2.1).symm⟩

theorem D_uIn (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hθ : θ ∈ ψ.source ∩ O) :
    (NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ) =
      fderivWithin ℝ (coord χ (P.phase θ)) (side J.carrier E) (coords χ p) :=
  ((P.phase_differentiable hχ hψ hp hx hθ).fderivWithin
    (NormalSlab.side_unique J E _ ⟨hp,mem_univ _⟩)).symm

variable [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The phase in charts, with all fields of `LocalOptics`. -/
def optics (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) :
    LocalOptics (ℝ × E) G where
  toLocalMetric := D.chart hχ (P.open_angles ψ)
  n := D.lapseIn χ
  τ := .fst ℝ ℝ E
  T := D.TIn χ
  u := P.uIn χ ψ
  smooth_n := fun _ hz => (D.smooth_lapseIn (mem_patchK.mp hz) hχ).mono inter_subset_left
  smooth_T := fun _ hz => (((D.smooth_lapseIn (mem_patchK.mp hz) hχ).inv
    (D.lapseIn_pos (mem_patchK.mp hz)).ne').prodMk contDiffWithinAt_const).mono inter_subset_left
  smooth_u := P.smooth_uIn hχ hψ
  positive := fun _ hz => D.lapseIn_pos (mem_patchK.mp hz)
  unit := fun _ hz => D.TIn_unit (mem_patchK.mp hz)
  lower := fun _ hz => D.TIn_pair (mem_patchK.mp hz)
  rising := by
    intro q hq
    obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
    change 0 < (NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ)
      (D.TIn χ (coords χ p))
    have hd := P.phase_differentiable hχ hψ hp hx hθ
    rw [P.D_uIn hχ hψ hp hx hθ,D.rate_chart hp hx hd.differentiableWithinAt]
    exact P.positive p hp θ hθ.2
  null := by
    intro q hq
    obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
    change (NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ)
      ((D.metricIn χ (coords χ p)).inverse
        ((NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ))) = 0
    have hd := (P.phase_differentiable hχ hψ hp hx hθ).differentiableWithinAt
    have hz := coords_mem (χ := χ) hp hx
    have h := D.grad_chart hχ hp hx hd
    rw [P.D_uIn hχ hψ hp hx hθ,D.cometric hχ hz,D.rate_chart hp hx hd,P.rate_sq hp hθ.2,← h]
    have hi := (D.spatialIn_invertible hz hχ).self_apply_inverse
      ((fderivWithin ℝ (coord χ (P.phase θ)) (side J.carrier E) (coords χ p)).comp (.inr ℝ ℝ E))
    rw [← h] at hi
    have hg : fderivWithin ℝ (coord χ (P.phase θ)) (side J.carrier E) (coords χ p)
        (0,differential hχ hx (D.grad p (P.phase θ))) =
          D.h p.1 p.2 (P.gradU p θ) (P.gradU p θ) := by
      rw [← D.spatialIn_coords hχ hx]
      exact (DFunLike.congr_fun hi _).symm
    exact (congrArg (_ + ·) hg).trans (neg_add_cancel _)

end PositivePhase
end Curvature.Optical.AngularGeometry
