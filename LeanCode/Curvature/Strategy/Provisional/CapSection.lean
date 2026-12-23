import Curvature.Optical.Buffer.Product
import Curvature.Optical.InitialCap.Evolution.Rows
import Curvature.Strategy.Provisional.ScreenFrame
import Curvature.Strategy.Provisional.Labels

/-!
# The cap sections of the signed faces in graph labels

For Definition `st:fd152-2:cap-bounds`. At time zero the level `{v_σ(0,·,ω) = c}` is the graph of a
smooth function over `ω^⊥`, and `y ↦ X^g_0(c,y)` parametrizes it by the orthogonal projection. So
the cap of a face is a section in the sense of Definition `st:fd096-3:fields`, for the seed
`v_σ(0,·)`, with the fields of the signed phase at time zero restricted to spatial vectors.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Curvature.Optical.Slab ContDiff Topology Manifold RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum mu Bb)
open Initial
open Initial.Inversion (Seed)
open Optical
open Optical.Buffer (coefMatrix)
open Optical.InitialCap (Arrays Section pull)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)
open RicciCoordinates (Mat field form)
open Sobolev (axis)

set_option synthInstance.maxSize 3072

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "ι" => ContinuousLinearMap.inr ℝ ℝ Space

variable {S Λ : ℝ}

/-! ### The seed and the fields -/

/-- The phase `v_σ(0,·,·)` at time zero. -/
def capSeed (T : TransportedDatum S) (σ : Sign) : Seed := fun q => T.v σ (0,q.1) q.2

/-- The fields of the signed phase at time zero, on spatial vectors. The screen forms are extended
by the screen projection. Here `M` is `μ = Bτ - ντ` and `H` is `Bb`. -/
def capArrays (T : TransportedDatum S) (σ : Sign) : Arrays where
  g x := coefMatrix (T.slab.slice (0,x))
  k x := coefMatrix (T.slab.k (0,x))
  n x := T.slab.n (0,x)
  b θ x := T.b σ (0,x) θ
  N θ x := T.V σ (0,x) θ
  proj θ x := T.proj σ (0,x) θ
  chi θ x := pull ((T.phase σ).jet (0,x) θ).chi ι
  kP θ x := pull ((T.phase σ).jet (0,x) θ).eta ι
  tau θ x := PhaseSlab.tau (T.phase σ) (0,x) θ
  kappa θ x := ((T.phase σ).jet (0,x) θ).kappa.comp ι
  kappaBar θ x := ((T.phase σ).jet (0,x) θ).U.comp ι
  zeta θ x := ((T.phase σ).jet (0,x) θ).zeta.comp ι
  dlogb θ x := (((T.phase σ).jet (0,x) θ).db.comp ((T.phase σ).jet (0,x) θ).proj).comp ι
  d θ x := ((T.phase σ).jet (0,x) θ).d
  nu θ x := ((T.phase σ).jet (0,x) θ).nu
  M θ x := mu (T.phase σ) (0,x) θ
  H θ x := Bb (T.phase σ) (0,x) θ

/-- The matrix of the initial metric gives back the metric. -/
theorem capArrays_metric (T : TransportedDatum S) (σ : Sign) (x : Space) :
    field (capArrays T σ).g x = T.slab.slice (0,x) := Buffer.form_coef _

theorem capArrays_second (T : TransportedDatum S) (σ : Sign) (x : Space) :
    field (capArrays T σ).k x = T.slab.k (0,x) := Buffer.form_coef _

/-! ### The adapted orthogonal matrix -/

section Matrix
variable {θ : Sphere} (a : AngularBasis θ)

/-- The orthonormal basis `(a₀,a₁,ω)` of `ℝ³`. -/
def adaptedAxes (j : Fin 3) : Space := ![(a 0 : Space),(a 1 : Space),θ.val] j

/-- The orthogonal matrix with the columns `(a₀,a₁,ω)`. -/
def adaptedMatrix : Mat 3 := .of fun i j => adaptedAxes a j i

theorem adaptedAxes_normal (i : Fin 2) : ⟪(a i : Space),θ.val⟫ = 0 := by
  have h := (Angular.planeAt_eq θ).le (a i).property
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm] at h

theorem adaptedAxes_plane (i j : Fin 2) : ⟪(a i : Space),(a j : Space)⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp a.orthonormal i j

theorem adaptedAxes_inner (i j : Fin 3) :
    ⟪adaptedAxes a i,adaptedAxes a j⟫ = if i = j then 1 else 0 := by
  have h : ⟪θ.val,θ.val⟫ = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp θ.property,one_pow]
  fin_cases i <;> fin_cases j
  · exact adaptedAxes_plane a 0 0
  · exact adaptedAxes_plane a 0 1
  · exact adaptedAxes_normal a 0
  · exact adaptedAxes_plane a 1 0
  · exact adaptedAxes_plane a 1 1
  · exact adaptedAxes_normal a 1
  · exact (real_inner_comm _ _).trans (adaptedAxes_normal a 0)
  · exact (real_inner_comm _ _).trans (adaptedAxes_normal a 1)
  · exact h

theorem adaptedMatrix_orthogonal : (adaptedMatrix a)ᵀ * adaptedMatrix a = 1 := by
  refine Matrix.ext fun i j => ?_
  have h := adaptedAxes_inner a j i
  rw [PiLp.inner_apply] at h
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [adaptedMatrix,Matrix.transpose_apply,Matrix.of_apply]
  simpa only [RCLike.inner_apply,conj_trivial,eq_comm (a := j)] using h

theorem adaptedMatrix_axis (j : Fin 3) :
    euclideanOperator (adaptedMatrix a) (axis j) = adaptedAxes a j := by
  rw [euclideanOperator_apply]
  ext i
  simp [axis,adaptedMatrix,Matrix.mulVec_single,Matrix.col]

/-- The transposed matrix takes the inner products with the axes. -/
theorem adaptedMatrix_transpose (x : Space) (j : Fin 3) :
    euclideanOperator (adaptedMatrix a)ᵀ x j = ⟪adaptedAxes a j,x⟫ := by
  rw [euclideanOperator_apply,PiLp.inner_apply]
  change ∑ i, (adaptedMatrix a)ᵀ j i * x i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  change adaptedAxes a j i * x i = x i * adaptedAxes a j i
  exact mul_comm _ _

/-- The coordinates of a point in the adapted basis. -/
theorem adaptedMatrix_point (x : Space) :
    EntireGraph.foot (adaptedMatrix a) x = planeCoordinates a x ∧
      EntireGraph.height (adaptedMatrix a) x = ⟪θ.val,x⟫ := by
  refine ⟨PiLp.ext fun i => ?_,adaptedMatrix_transpose a x 2⟩
  refine (adaptedMatrix_transpose a x i.castSucc).trans ?_
  fin_cases i <;> rfl

end Matrix

/-! ### The cap sections -/

namespace LabelCharts

variable {T : TransportedDatum S} {h : UniformDatum T Λ} (L : LabelCharts h) (σ : Sign)
  (θ : Sphere) (c : ℝ)

/-- A point of the level with label `y` is a point of the graph over `ω^⊥`. -/
theorem graph_point (y : R₂) : EntireGraph.F (adaptedMatrix (L.plane σ θ))
    (fun y => ⟪θ.val,L.graph σ θ 0 (c,y)⟫) y = L.graph σ θ 0 (c,y) := by
  have hy : planeCoordinates (L.plane σ θ) (L.graph σ θ 0 (c,y)) = y :=
    congrArg Prod.snd (L.graph_zero σ θ (c,y))
  obtain ⟨h₁,h₂⟩ := adaptedMatrix_point (L.plane σ θ) (L.graph σ θ 0 (c,y))
  have hp := EntireGraph.project (adaptedMatrix_orthogonal (L.plane σ θ)) (L.graph σ θ 0 (c,y))
  rw [h₁,h₂,hy] at hp
  exact hp

/-- The level `{v_σ(0,·,ω) = c}` as a graph over the plane basis of the labels. -/
def capSection : Section (capSeed T σ) θ c where
  Q := adaptedMatrix (L.plane σ θ)
  orthogonal := adaptedMatrix_orthogonal _
  vertical := adaptedMatrix_axis _ 2
  f y := ⟪θ.val,L.graph σ θ 0 (c,y)⟫
  smooth := contDiff_const.inner ℝ
    ((L.graph σ θ 0).contDiff.comp (contDiff_const.prodMk contDiff_id))
  level := by
    refine Set.ext fun x => ⟨?_,fun hx => ?_⟩
    · rintro ⟨y,rfl⟩
      rw [L.graph_point σ θ c y]
      exact congrArg Prod.fst (L.graph_zero σ θ (c,y))
    · refine ⟨planeCoordinates (L.plane σ θ) x,(L.graph_point σ θ c _).trans ?_⟩
      have hs := L.graph_symm σ θ 0 (zero_time T) x
      rw [h.back_zero] at hs
      have hc : graphLabels T σ (L.plane σ θ) x = (c,planeCoordinates (L.plane σ θ) x) :=
        Prod.ext hx rfl
      rw [← hc,← hs,(L.graph σ θ 0).apply_symm_apply]
  regular x _ := T.momentum_ne_zero (p := (0,x)) (zero_time T)

/-- The section is the initial slice of the graph chart at the level `c`. -/
theorem capSection_X (y : R₂) : (L.capSection σ θ c).X y = (L.graphChart σ θ).X (0,(c,y)) :=
  L.graph_point σ θ c y

theorem capSection_tangent (y w : R₂) : fderiv ℝ (L.capSection σ θ c).X y w =
    spatialDeriv (L.graphChart σ θ).X (0,(c,y)) (0,w) := by
  have h₁ := (((L.graphChart σ θ).smooth.spatial (zero_time T)).differentiable (by simp)
    (c,y)).hasFDerivAt
  have h₂ := h₁.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) c y)
  rw [show (L.capSection σ θ c).X = fun y => (L.graphChart σ θ).X (0,(c,y)) from
    funext (L.capSection_X σ θ c)]
  exact DFunLike.congr_fun h₂.fderiv w

/-- The metric induced on the section is the metric `γ_g(0)` of the graph labels. -/
theorem capSection_gamma (y : R₂) : (L.capSection σ θ c).gamma (capArrays T σ).g y =
    (L.graphChart σ θ).sectionMatrix (0,(c,y)) := by
  have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = axis i :=
    EuclideanSpace.basisFun_apply ..
  refine Matrix.ext fun i j => ?_
  rw [Section.gamma_apply,Section.Z,Section.Z,L.capSection_tangent,L.capSection_tangent,
    L.capSection_X]
  change field (capArrays T σ).g _ _ _ = T.slab.slice (0,_)
    (spatialDeriv _ _ (0,EuclideanSpace.basisFun (Fin 2) ℝ i))
    (spatialDeriv _ _ (0,EuclideanSpace.basisFun (Fin 2) ℝ j))
  rw [capArrays_metric,hb,hb]

end LabelCharts
end Curvature.Strategy.Provisional
