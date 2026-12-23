import Curvature.Optical.Bootstrap.Prefix.Positive
import Curvature.Strategy.Provisional.Labels
import Curvature.Strategy.Provisional.Ordinary.Flux

/-!
# Curvature paths in the graph labels

Definition `st:fd152-2:graph-paths`. For each sign and angle an oriented orthonormal basis of `ω^⊥`
gives the transported graph chart `X^g`, whose differential has a jointly smooth inverse. On the
level `c` the components of `(α,β,ρ,ς,β̲)` in the coordinate vectors `Z_i = ∂_{y^i}X^g(c,y)` are
continuous in time over `[0,S]` as elements of the real space `L²(dy)`, with Euclidean lengths of
the entries. The definition asks for no quantitative bound.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Bootstrap (ClassicalPath)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} {T : TransportedDatum S}

namespace FaceChart

variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) {t : ℝ}

/-! ### The inverse differential -/

/-- The inverse of the spatial differential of the chart. -/
def inverseDifferential (p : ℝ × FaceLabels) : Space →L[ℝ] FaceLabels :=
  spatialDeriv C.inverse (p.1,C.X p)

/-- It is jointly smooth in the time and the labels, up to the caps. -/
theorem inverseDifferential_smooth : Slab.Smooth (Icc 0 S) C.inverseDifferential := fun z hz =>
  (C.slices.smooth (z.1,C.X z) ⟨hz.1,mem_univ _⟩).spatial.substitute (C.smooth z hz) hz Subset.rfl

theorem inverseDifferential_left (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    C.inverseDifferential (t,q) ∘L spatialDeriv C.X (t,q) = .id ℝ FaceLabels :=
  ContinuousLinearMap.ext fun w => C.inverse_deriv ht q w

theorem inverseDifferential_right (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    spatialDeriv C.X (t,q) ∘L C.inverseDifferential (t,q) = .id ℝ Space := by
  have hI := ((C.slices.smooth.spatial ht).differentiable (by simp) (C.X (t,q))).hasFDerivAt
  have hX := ((C.smooth.spatial ht).differentiable (by simp)
    (C.inverse (t,C.X (t,q)))).hasFDerivAt
  have hc := hX.comp (C.X (t,q)) hI
  have he : (fun q => C.X (t,q)) ∘ (fun x => C.inverse (t,x)) = id :=
    funext (C.slices.left t ht)
  rw [he,C.slices.right t ht] at hc
  exact hc.unique (hasFDerivAt_id _)

/-! ### Components in the coordinate vectors -/

/-- The components `F(Z_{i₁},…,Z_{i_k})` on the face of level c, in the coordinate vectors
`Z_i = ∂_{y^i}X(c,y)` and with the Euclidean length of the entries. -/
def components (c : ℝ) {k : ℕ} (F : SlotField k) (p : ℝ × R₂) :
    EuclideanSpace ℝ (Fin k → Fin 2) :=
  WithLp.toLp 2 fun i => F (C.face c p) fun a => C.tangent (p.1,(c,p.2)) (i a)

/-- The components of `(α,β,ρ,ς,β̲)` on the face of level c are continuous in time over `[0,S]` into
the real space `L²(dy)`. -/
structure CurvaturePaths (o : T.slab.Oriented) (c : ℝ) : Prop where
  alpha : ClassicalPath (s := S) (C.components c (alphaField T σ θ))
  beta : ClassicalPath (s := S) (C.components c (betaField T σ θ))
  rho : ClassicalPath (s := S) (C.components c (rhoField T σ θ))
  sigma : ClassicalPath (s := S) (C.components c (sigmaField T o σ θ))
  betaBar : ClassicalPath (s := S) (C.components c (betaBarField T σ θ))

variable {C} {C' : FaceChart T σ θ}

/-- Charts with the same inverse on `[0,S]` agree there. -/
theorem eq_of_inverse (he : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = C'.inverse (t,x))
    (ht : t ∈ Icc 0 S) : (fun q => C.X (t,q)) = fun q => C'.X (t,q) := by
  funext q
  have h := C.slices.left t ht (C'.X (t,q))
  rwa [he t ht,C'.slices.right t ht] at h

theorem components_congr (he : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = C'.inverse (t,x))
    (ht : t ∈ Icc 0 S) (c : ℝ) {k : ℕ} (F : SlotField k) (y : R₂) :
    C.components c F (t,y) = C'.components c F (t,y) := by
  have hX := eq_of_inverse he ht
  have hf : C.face c (t,y) = C'.face c (t,y) := Prod.ext rfl (congrFun hX (c,y))
  have hd : C.tangent (t,(c,y)) = C'.tangent (t,(c,y)) := funext fun i => Prod.ext rfl
    (congrArg (fun f : FaceLabels → Space => fderiv ℝ f (c,y) (0,EuclideanSpace.basisFun _ ℝ i)) hX)
  unfold components
  rw [hf,hd]

theorem CurvaturePaths.congr {o : T.slab.Oriented} {c : ℝ} (H : C.CurvaturePaths o c)
    (he : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = C'.inverse (t,x)) : C'.CurvaturePaths o c := by
  have hp {k : ℕ} {F : SlotField k} (h : ClassicalPath (s := S) (C.components c F)) :
      ClassicalPath (s := S) (C'.components c F) := by
    obtain ⟨v,hv,hu⟩ := h
    exact ⟨v,hv,fun t => (hu t).trans (.of_forall fun y => components_congr he t.2 c F y)⟩
  exact ⟨hp H.alpha,hp H.beta,hp H.rho,hp H.sigma,hp H.betaBar⟩

end FaceChart

/-! ### Oriented graph charts and their paths -/

/-- For each sign and angle an orthonormal basis of `ω^⊥` and the transported graph chart, the
inverse of `x ↦ (v_σ(0,F_t⁻¹x),proj_{ω^⊥}F_t⁻¹x)`, where the basis is oriented as in
`st:fd152-2:labels`. The chart and its inverse are jointly smooth up to the caps. -/
structure GraphCharts (h : UniformDatum T Λ) (o : T.slab.Oriented) where
  plane : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ
  chart : ∀ σ θ, FaceChart T σ θ
  inverse_eq : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ x,
    (chart σ θ).inverse (t,x) = graphLabels T σ (plane σ θ) (h.back σ θ (t,x))
  positive : ∀ σ θ, (chart σ θ).Positive o

variable {h : UniformDatum T Λ} {o : T.slab.Oriented}

/-- The path condition on every face of the charts. -/
def GraphCharts.Paths (G : GraphCharts h o) : Prop :=
  ∀ σ θ c, (G.chart σ θ).CurvaturePaths o c

/-- Only the bases enter the path condition. -/
theorem GraphCharts.paths_iff {G G' : GraphCharts h o} (hp : G.plane = G'.plane) :
    G.Paths ↔ G'.Paths := by
  have he (σ θ) : ∀ t ∈ Icc 0 S, ∀ x, (G.chart σ θ).inverse (t,x) = (G'.chart σ θ).inverse (t,x) :=
    fun t ht x => by rw [G.inverse_eq σ θ t ht,G'.inverse_eq σ θ t ht,hp]
  exact ⟨fun H σ θ c => (H σ θ c).congr (he σ θ),
    fun H σ θ c => (H σ θ c).congr fun t ht x => (he σ θ t ht x).symm⟩

/-- **Definition** `st:fd152-2:graph-paths`. Oriented graph charts whose five curvature components
in the coordinate vectors are continuous in time into `L²(dy)` on every face. -/
structure GraphPaths (h : UniformDatum T Λ) (o : T.slab.Oriented) extends GraphCharts h o where
  paths : toGraphCharts.Paths

namespace PrefixLabels

variable (L : PrefixLabels h o)

/-- The graph charts of the labels. -/
def graphCharts : GraphCharts h o where
  plane := L.plane
  chart := L.graphChart
  inverse_eq σ θ t ht x := L.graph_symm σ θ t ht x
  positive := L.positive

/-- The path condition in the oriented bases and graph charts of the labels. -/
def Paths : Prop := L.graphCharts.Paths

/-- The definition in the bases of the labels gives the paths of the labels. -/
theorem paths_of_graph (G : GraphPaths h o) (hp : G.plane = L.plane) : L.Paths :=
  (GraphCharts.paths_iff (G := G.toGraphCharts) (G' := L.graphCharts) hp).mp G.paths

/-- Labels with the path condition give the definition. -/
def Paths.toGraphPaths {L : PrefixLabels h o} (H : L.Paths) : GraphPaths h o :=
  ⟨L.graphCharts,H⟩

end PrefixLabels

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The paths for prefix inputs with normal comparison `Λ`. -/
abbrev Inputs.GraphPaths (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) :=
  Provisional.GraphPaths (I.uniformDatum hc) I.orientation

end Curvature.Strategy.Provisional
