import Curvature.Initial.Bounds.Graphs
import Curvature.Optical.PreparedInitial.Seed.Basic
import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.Optical.FixedFace.Slots

/-!
# Fields on the initial cap and the graphs of its levels

Definition `st:fd096-3:fields`. A slice carries the physical and the
auxiliary pair, their common phase and a positive lapse. All fields use
the Cartesian calculus on the open set where the phase is regular. The
graphs allow either orientation of the orthonormal horizontal axes.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Inversion (Seed)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-- A bilinear form composed with the same linear map in both slots. -/
def pull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : Chart.Form F) (S : E →L[ℝ] F) : Chart.Form E :=
  T.bilinearComp S S

@[simp] theorem pull_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Chart.Form F) (S : E →L[ℝ] F) (v z : E) :
    pull T S v z = T (S v) (S z) := rfl

section Regular
variable {g : Field} {u : Seed}

theorem phase_smooth (hu : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ u) (w : Sphere) :
    ContDiff ℝ ∞ (fun x => u (x,w)) :=
  (hu.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

/-- The Cartesian metric on the open set where the phase is regular. -/
def metricOn (hg : Inversion.Metric g) (hu : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ u) (w : Sphere) :
    Double.Metric where
  Ω := {x | Dx u w x ≠ 0}
  g := g
  open_set := isOpen_ne_fun ((phase_smooth hu w).continuous_fderiv (by simp)) continuous_const
  regular := (hg.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  positive x _ := hg.positive x

def phaseOn (hg : Inversion.Metric g) (hu : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ u) (w : Sphere) :
    Double.Phase (metricOn hg hu w) where
  u x := u (x,w)
  regular := ((phase_smooth hu w).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)).contDiffOn
  nonzero x hx he := hx (ContinuousLinearMap.ext fun v => by
    rw [Dx,← (metricOn hg hu w).gradient_pair hx,he,map_zero,_root_.zero_apply])

end Regular

/-- The angular differential of an array at fixed Cartesian position. -/
def delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Sphere → Ambient → E)
    (w : Sphere) (x : Ambient) (e : planeAt w) : E := AngularChain.d (fun z => F z x) w e

/-- The physical pair, the auxiliary pair, their common phase and a positive lapse. -/
structure Slice where
  g : Field
  k : Field
  h : Field
  l : Field
  u : Seed
  n : Ambient → ℝ
  metric : Inversion.Metric g
  second : ContDiff ℝ ∞ k
  symmetric : ∀ x, (k x).IsSymm
  auxiliary : Inversion.Metric h
  auxiliary_second : ContDiff ℝ ∞ l
  seed : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ u
  lapse : ContDiff ℝ ∞ n
  positive : ∀ x, 0 < n x

/-- The slice of a cap input below the threshold of the seed. -/
def slice {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (B : StripSelection.Frame) {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x) :
    Slice where
  g := D.h
  k := D.l
  h := D.g
  l := D.k
  u := P.U D hs B
  n := n
  metric := ⟨(Cap.physical D).metric,(Cap.physical D).positive⟩
  second := D.physical_smooth.2
  symmetric := (Cap.physical D).symm
  auxiliary := ⟨D.smooth_metric,D.positive⟩
  auxiliary_second := D.smooth_second
  seed := P.smooth D hs B
  lapse := hn
  positive := hp

namespace Slice
variable (C : Slice) (w : Sphere) (x : Ambient)

def domain : Set Ambient := {x | Dx C.u w x ≠ 0}

theorem domain_open : IsOpen (C.domain w) := (metricOn C.metric C.seed w).open_set

/-- The physical metric on the regular set of the phase. -/
abbrev phys : Double.Metric := metricOn C.metric C.seed w

/-- The auxiliary metric on the same set. -/
abbrev aux : Double.Metric := metricOn C.auxiliary C.seed w

abbrev phase (x : Ambient) := C.u (x,w)

/-! ## The auxiliary foliation -/

def a : ℝ := ((C.aux w).length x ((C.aux w).grad (C.phase w) x))⁻¹

def Na : Ambient := C.a w x • (C.aux w).grad (C.phase w) x

def auxProj : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient - ((C.aux w).dot x (C.Na w x)).smulRight (C.Na w x)

def auxTheta : Chart.Form Ambient :=
  C.a w x • pull ((C.aux w).hess (C.phase w) x) (C.auxProj w x)

/-! ## The physical foliation -/

def b : ℝ := ((C.phys w).length x ((C.phys w).grad (C.phase w) x))⁻¹

/-- The unit normal in the direction of decreasing phase. -/
def N : Ambient := -(C.b w x • (C.phys w).grad (C.phase w) x)

def proj : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient - ((C.phys w).dot x (C.N w x)).smulRight (C.N w x)

def theta : Chart.Form Ambient :=
  C.b w x • pull ((C.phys w).hess (C.phase w) x) (C.proj w x)

/-- The initial null second form `-Θ-k(Π·,Π·)`. -/
def chi : Chart.Form Ambient := -C.theta w x - pull (field C.k x) (C.proj w x)

def tau : ℝ := (C.phys w).trace x (C.chi w x)

/-- The differential of a spatial scalar along the section. -/
def dP (f : Ambient → ℝ) : Ambient →L[ℝ] ℝ := (fderiv ℝ f x).comp (C.proj w x)

def kP : Chart.Form Ambient := pull (field C.k x) (C.proj w x)

def kappa : Ambient →L[ℝ] ℝ := (field C.k x (C.N w x)).comp (C.proj w x)

def dlogb : Ambient →L[ℝ] ℝ := C.dP w x (fun y => Real.log (C.b w y))

def zeta : Ambient →L[ℝ] ℝ := C.kappa w x + C.dlogb w x

def kappaBar : Ambient →L[ℝ] ℝ := C.kappa w x - C.dP w x (fun y => Real.log (C.n y))

/-- The derivative of a scalar along the normal of the foliation. -/
def normal (f : Ambient → ℝ) : ℝ := fderiv ℝ f x (C.N w x)

def d : ℝ := field C.k x (C.N w x) (C.N w x) - C.normal w x (fun y => Real.log (C.n y))

def nu : ℝ := field C.k x (C.N w x) (C.N w x) + C.normal w x (fun y => Real.log (C.n y))

/-! ## Angular differentials at a fixed point -/

def W (e : planeAt w) : Ambient := delta C.N w x e

def cChi (e : planeAt w) : Chart.Form Ambient := pull (delta C.chi w x e) (C.proj w x)

def cZeta (e : planeAt w) : Ambient →L[ℝ] ℝ := (delta C.zeta w x e).comp (C.proj w x)

/-! ## The scalar combinations at the initial boundary -/

/-- The boundary value of the ingoing derivative of the lapse. -/
def H : ℝ := -(C.b w x * C.d w x) - 2 * C.normal w x (C.b w)

/-- The squared length of the symmetric null second form in the physical metric. -/
def chiSq : ℝ :=
  Chart.traceL (((C.phys w).raise x (C.chi w x)).comp ((C.phys w).raise x (C.chi w x)))

/-- The boundary value of the mass aspect. -/
def M : ℝ := -(2 * C.normal w x (C.tau w)) - C.chiSq w x - (C.d w x + C.nu w x) * C.tau w x

end Slice

/-! ## Levels as graphs -/

/-- A level that is a smooth global graph over the plane orthogonal to
the direction, in any ordered orthonormal basis of that plane. -/
structure Section (u : Seed) (w : Sphere) (v : ℝ) where
  Q : Mat 3
  orthogonal : Qᵀ * Q = 1
  vertical : euclideanOperator Q (axis 2) = w.val
  f : Plane → ℝ
  smooth : ContDiff ℝ ∞ f
  level : EntireGraph.P Q f = {x | u (x,w) = v}
  regular : ∀ x, u (x,w) = v → Dx u w x ≠ 0

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ} (S : Section u w v) (g : Field)

def X (y : Plane) : Ambient := EntireGraph.F S.Q S.f y

/-- The horizontal orthonormal axes. -/
def e (i : Fin 2) : Ambient := EntireGraph.base S.Q (axis i)

theorem base_mem (y : Plane) : EntireGraph.base S.Q y ∈ planeAt w := by
  rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm,
    ← S.vertical]
  exact (show EntireGraph.base S.Q y ∈ {x | ⟪x,euclideanOperator S.Q (axis 2)⟫ = 0} by
    rw [← EntireGraph.base_range S.orthogonal]; exact ⟨y,rfl⟩)

/-- The horizontal axes give an isometry onto the plane orthogonal to the direction. -/
def horizontal : Plane →ₗᵢ[ℝ] planeAt w where
  toLinearMap := ((euclideanOperator S.Q).toLinearMap.comp
    (Parabolic.Graph.pointMap.toLinearMap.comp (LinearMap.inl ℝ Plane ℝ))).codRestrict _ S.base_mem
  norm_map' y := by
    change ‖euclideanOperator S.Q (Parabolic.Graph.point y 0)‖ = _
    rw [Local.norm_map S.orthogonal,GlobalHeight.norm_horizontal]

def L : Plane ≃ₗᵢ[ℝ] planeAt w :=
  LinearIsometryEquiv.ofSurjective S.horizontal (by
    intro x
    have hx : x.val ∈ Set.range (EntireGraph.base S.Q) := by
      rw [EntireGraph.base_range S.orthogonal,S.vertical]
      change ⟪x.val,w.val⟫ = 0
      rw [real_inner_comm,← Submodule.mem_orthogonal_singleton_iff_inner_right,
        ← Angular.planeAt_eq]
      exact x.property
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩)

theorem L_val (y : Plane) : (S.L y).val = EntireGraph.base S.Q y := rfl

theorem X_eq (y : Plane) : S.X y = (S.L y).val + S.f y • w.val := by
  rw [X,EntireGraph.graph_eq,S.vertical]
  rfl

theorem X_smooth : ContDiff ℝ ∞ S.X := EntireGraph.smooth S.smooth S.Q

theorem X_level (y : Plane) : u (S.X y,w) = v := by
  have h : S.X y ∈ EntireGraph.P S.Q S.f := ⟨y,rfl⟩
  rwa [S.level] at h

theorem X_regular (y : Plane) : Dx u w (S.X y) ≠ 0 := S.regular _ (S.X_level y)

theorem X_apply (y : Plane) : S.X y = (∑ i, y i • S.e i) + S.f y • w.val := by
  rw [X,EntireGraph.graph_eq,S.vertical]
  refine congrArg (· + S.f y • w.val) ?_
  have hb : EntireGraph.base S.Q = (euclideanOperator S.Q).comp
      (Parabolic.Graph.pointMap.comp (ContinuousLinearMap.inl ℝ Plane ℝ)) := rfl
  rw [hb]
  conv_lhs => rw [← Sobolev.sum_coord_axis y]
  rw [map_sum]
  simp_rw [map_smul]
  rfl

def Z (i : Fin 2) (y : Plane) : Ambient := fderiv ℝ S.X y (axis i)

def gamma (y : Plane) : Mat 2 := EntireGraph.induced S.Q g S.f y

theorem gamma_apply (y : Plane) (i j : Fin 2) :
    S.gamma g y i j = form (g (S.X y)) (S.Z i y) (S.Z j y) := by
  rw [← RicciCoordinates.form_axis (S.gamma g y) i j]
  exact EntireGraph.pullback S.smooth S.Q g y _ _

def J (y : Plane) : ℝ := √(S.gamma g y).det

open scoped MatrixOrder in
/-- The positive inverse square root of the induced metric matrix. -/
def E (y : Plane) : Mat 2 := CFC.sqrt (S.gamma g y)⁻¹

/-- The orthonormal frame in graph coordinates. -/
def frame (a : Fin 2) (y : Plane) : Plane := ∑ i, S.E g y a i • axis i

/-- The ambient representative of the orthonormal frame. -/
def tangent (a : Fin 2) (y : Plane) : Ambient := ∑ i, S.E g y a i • S.Z i y

theorem tangent_eq (a : Fin 2) (y : Plane) :
    S.tangent g a y = fderiv ℝ S.X y (S.frame g a y) := by
  rw [frame,map_sum]
  simp_rw [map_smul]
  rfl

/-- The metric area of the section as a measure on space. -/
def area : Measure Ambient := EntireGraph.area S.Q g S.f

/-! ## Restricted fields -/

def scalar (f : Ambient → ℝ) : Bootstrap.Field 0 := Bootstrap.scalar fun y => f (S.X y)

def covector (α : Ambient → Ambient →L[ℝ] ℝ) : Bootstrap.Field 1 := fun y =>
  FixedFace.covector (fun z => (α (S.X z.2)).comp (fderiv ℝ S.X z.2)) (0,y)

def bilinear (T : Ambient → Chart.Form Ambient) : Bootstrap.Field 2 := fun y =>
  FixedFace.bilinear (fun z => pull (T (S.X z.2)) (fderiv ℝ S.X z.2)) (0,y)

end Section
end Curvature.Optical.InitialCap
