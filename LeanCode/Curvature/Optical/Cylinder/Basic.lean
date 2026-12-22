import Curvature.Optical.ClosedData.Metric
import Curvature.Measure.Coarea.NullSetting.Basic
import Curvature.Connection.Setting.External
import Curvature.Interpolation.Norm
import Curvature.Sharp.Frame.Components

/-!
# The Riemannian cylinder and the spatial connection

Definition `st:first-optical:cylinder-def`. The ambient manifold can
have time faces. The chart of the null level is a parametrization
over time, with an inverse smooth on the level. There is no global
normal-coordinate, maximality, vacuum or comparability assumption.
The first slot of a cylinder one-form uses its cylinder connection.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Cylinder

open Sharp (X)
open Chart (Form Lin)
open Sobolev (axis)

abbrev Base := ℝ × X
abbrev domain (s : ℝ) := ClosedData.cylinder 0 s X

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

local notation "C" => 𝓘(ℝ,Base)

/-- The positive optical convention. The spatial gradient is the
orthogonal projection of the spacetime gradient along T. -/
def b (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t u : M → ℝ) (p : M) :=
  let v := Coarea.sliceGradient I g t u p
  (√(g p v v))⁻¹

def N (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t u : M → ℝ)
    (p : M) : TangentSpace I p :=
  -b I g t u p • Coarea.sliceGradient I g t u p

def L (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t u : M → ℝ)
    (p : M) : TangentSpace I p :=
  normal I g t p + N I g t u p

def B (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t u : M → ℝ)
    (p : M) : TangentSpace I p :=
  normal I g t p - N I g t u p

structure Data (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (g : BilinearField I M) (t u : M → ℝ) (s u₀ : ℝ) where
  dim : finrank ℝ E = 4
  atlas : HasChartExtensions I I (id : M → M)
  metric : IsLorentzian I g
  orientation : DivCurl.TimeOrientation I g
  clock : SmoothScalar I t
  timelike : ∀ p, clockSquare I g t p < 0
  future : ∀ p, orientation.future p (normal I g t p)
  phase : SmoothScalar I u
  optical : ∀ p, mvfderiv I u p (normal I g t p) = (b I g t u p)⁻¹
  positive : ∀ p, 0 < mvfderiv I u p (normal I g t p)
  time : s ∈ Ioc 0 1
  Φ : Base → M
  smooth : ContMDiffOn C I ∞ Φ (domain s)
  extension : ∀ z ∈ domain s, ∀ a, Φ z ∈ (extChartAt I a).source →
    Coarea.ExtendsAt ∞ (domain s) z (extChartAt I a ∘ Φ)
  bijective : BijOn Φ (domain s) {p | u p = u₀ ∧ t p ∈ Icc 0 s}
  inverse : ∀ z ∈ domain s, ∃ U : Set M, IsOpen U ∧ Φ z ∈ U ∧
    ∃ ψ : M → Base, ContMDiffOn I C ∞ ψ U ∧ ∀ y ∈ domain s, Φ y ∈ U → ψ (Φ y) = y
  over_time : ∀ z ∈ domain s, t (Φ z) = z.1
  velocity : ∀ z ∈ domain s, mfderivWithin C I Φ (domain s) z (1,0) =
    lapse I g t (Φ z) • L I g t u (Φ z)

namespace Data

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev T (_A : Data I g t u s u₀) := normal I g t
abbrev n (z : Base) := lapse I g t (A.Φ z)

def screen (p : M) : Screen (TangentSpace I p) :=
  ⟨A.metric.toSmoothMetric.flat p,A.T p,N I g t u p⟩

def project (p : M) (v : TangentSpace I p) := v + g p v (A.T p) • A.T p

def spatialDerivative (F : ∀ p : M, TangentSpace I p) (p : M) (v : TangentSpace I p) :=
  A.project p (A.metric.vectorDerivative F p v)

def screenDerivative (F : ∀ p : M, TangentSpace I p) (p : M) (v : TangentSpace I p) :=
  (A.screen p).proj (A.metric.vectorDerivative F p v)

def projected {r : ℕ} (F : Cap.Ambient I M 0 r) : Cap.Ambient I M 0 r := fun p =>
  letI := tangent_finite I p
  (A.screen p).projectForm r (F p)

def tensorDerivative {r : ℕ} (V : ∀ p : M, TangentSpace I p) (F : Cap.Ambient I M 0 r) :=
  A.projected (Cap.along A.atlas g (finBasis ℝ E) V (A.projected F))

def k (p : M) (v w : TangentSpace I p) := A.metric.secondForm t p v w

def push (z : Base) : Base →L[ℝ] TangentSpace I (A.Φ z) :=
  mfderivWithin C I A.Φ (domain s) z

def lift (z : Base) : X →L[ℝ] TangentSpace I (A.Φ z) :=
  (A.push z).comp (ContinuousLinearMap.inr ℝ ℝ X)

def γ (z : Base) : Form X := pullForm (A.lift z) (g (A.Φ z))
def h (z : Base) : Form Base := ClosedData.productForm (A.n z) (A.γ z) +
  (2 * A.n z ^ 2) • (ContinuousLinearMap.fst ℝ ℝ X).smulRight (ContinuousLinearMap.fst ℝ ℝ X)

def J (z : Base) := √(Chart.gram (A.γ z) Sharp.Frame.basis).det
def area (r : ℝ) : Measure X := volume.withDensity fun x => ENNReal.ofReal (A.J (r,x))
def bulk : Measure Base :=
  (volume.restrict (domain s)).withDensity fun z => ENNReal.ofReal (A.J z)
def dV : Measure Base := A.bulk.withDensity fun z => ENNReal.ofReal (A.n z)

def generator (z : Base) : Base := ((A.n z)⁻¹,0)

def identify (z : Base) (v : Base) : TangentSpace I (A.Φ z) :=
  (A.n z * v.1) • N I g t u (A.Φ z) + A.lift z v.2

def χ (z : Base) (v w : X) :=
  g (A.Φ z) (A.metric.vectorDerivative (L I g t u) (A.Φ z) (A.lift z v)) (A.lift z w)

def kP (z : Base) (v w : X) := A.k (A.Φ z) (A.lift z v) (A.lift z w)
def θ (z : Base) (v w : X) := A.χ z v w + A.kP z v w
def κ (z : Base) (v : X) := A.k (A.Φ z) (N I g t u (A.Φ z)) (A.lift z v)
def v (z : Base) (w : X) :=
  mvfderiv I (Real.log ∘ lapse I g t) (A.Φ z) (A.lift z w)
def κBar (z : Base) (w : X) := A.κ z w - A.v z w
def δ (z : Base) := A.k (A.Φ z) (N I g t u (A.Φ z)) (N I g t u (A.Φ z))
def defect (z : Base) :=
  A.δ z - mvfderiv I (Real.log ∘ lapse I g t) (A.Φ z) (N I g t u (A.Φ z))

/-- The two columns of Gram–Schmidt in the section metric. -/
def axes (z : Base) : Fin 2 → X :=
  let x := axis (0 : Fin 2)
  let y := axis (1 : Fin 2)
  let a := (√(A.γ z x x))⁻¹ • x
  let w := y - A.γ z y a • a
  ![a,(√(A.γ z w w))⁻¹ • w]

def τ (z : Base) := ∑ i, A.χ z (A.axes z i) (A.axes z i)

def frame (z : Base) : Fin 3 → Base :=
  Fin.cons (A.generator z) (fun i => (0,A.axes z i))

def spatialFrame (i : Fin 3) (z : Base) := A.identify z (A.frame z i)

def Γ (z : Base) : Lin Base (Lin Base Base) :=
  (ContinuousLinearMap.compL ℝ Base (Lin Base ℝ) Base (A.h z).inverse).comp
    (Chart.koszul (fderivWithin ℝ A.h (domain s) z))

def nabla (Y : Base → Base) (z X : Base) :=
  fderivWithin ℝ Y (domain s) z X + A.Γ z X (Y z)

def curvature (z : Base) : Lin Base (Lin Base (Lin Base Base)) :=
  let R := fderivWithin ℝ A.Γ (domain s) z + Chart.composeGamma (A.Γ z)
  R - R.flip

def ricci (z X Y : Base) := Chart.traceL (A.curvature z |>.flip X |>.flip Y)

abbrev Section := ∀ z : Base, TangentSpace I (A.Φ z)
abbrev OneForm := ∀ z : Base, Base →L[ℝ] TangentSpace I (A.Φ z)

def IsSpatial (F : A.Section) : Prop :=
  ∀ z ∈ domain s, g (A.Φ z) (A.T (A.Φ z)) (F z) = 0

def IsSpatialForm (U : A.OneForm) : Prop := ∀ Y : Base, A.IsSpatial (fun z => U z Y)

/-- Differentiate a section along the face in the ambient chart of
the evaluation point, before projecting its output back to the leaf. -/
def nablaE (F : A.Section) (z X : Base) : TangentSpace I (A.Φ z) :=
  let p := A.Φ z
  let c := chartD I p p
  let W := fun y => chartD I p (A.Φ y) (F y)
  let G := A.metric.toSmoothMetric.representative p
  A.project p (c.inverse (fderivWithin ℝ W (domain s) z X +
    Chart.christoffel G (extChartAt I p p) (c (A.push z X)) (W z)))

def curvatureE (F : A.Section) (z X Y : Base) :=
  A.nablaE (fun y => A.nablaE F y Y) z X - A.nablaE (fun y => A.nablaE F y X) z Y

def Q (z X Y : Base) :=
  A.nablaE (fun y => A.identify y Y) z X - A.identify z (A.Γ z X Y)

def D (U : A.OneForm) (z X Y : Base) :=
  A.nablaE (fun y => U y Y) z X - U z (A.Γ z X Y)

def exterior (U : A.OneForm) (z X Y : Base) := A.D U z X Y - A.D U z Y X

def divergence (U : A.OneForm) (z : Base) :=
  ∑ i, A.D U z (A.frame z i) (A.frame z i)

def square (W : ∀ z : Base, Base → Base → TangentSpace I (A.Φ z)) (z : Base) :=
  ∑ i, ∑ j, g (A.Φ z) (W z (A.frame z i) (A.frame z j)) (W z (A.frame z i) (A.frame z j))

def shape (z X : Base) :=
  A.project (A.Φ z) (-(A.metric.vectorDerivative A.T (A.Φ z) (A.identify z X)))

def identifyL (z : Base) : Base →L[ℝ] TangentSpace I (A.Φ z) :=
  ((A.n z • ContinuousLinearMap.fst ℝ ℝ X).smulRight (N I g t u (A.Φ z))) +
    (A.lift z).comp (ContinuousLinearMap.snd ℝ ℝ X)

def K : A.OneForm := fun z =>
  let p := A.Φ z
  let V := -(A.metric.vectorDerivative A.T p).comp (A.identifyL z)
  let W : Base →ₗ[ℝ] ℝ := ((g p).toBilinForm.flip (A.T p)).comp V.toLinearMap
  V + W.toContinuousLinearMap.smulRight (A.T p)

theorem K_apply (z Y : Base) : A.K z Y = A.shape z Y := rfl

theorem project_spatial (p : M) (Y : TangentSpace I p) :
    g p (A.T p) (A.project p Y) = 0 := by
  have hn : g p (A.T p) (A.T p) = -1 := normal_unit (A.timelike _)
  rw [project,map_add,map_smul,hn,smul_eq_mul,mul_neg_one,A.metric.symm p Y,add_neg_cancel]

theorem K_spatial : A.IsSpatialForm A.K := by
  intro Y z _
  exact A.project_spatial (A.Φ z) _

theorem K_pair (z Y : Base) (W : TangentSpace I (A.Φ z))
    (hW : g (A.Φ z) (A.T (A.Φ z)) W = 0) :
    g (A.Φ z) (A.K z Y) W = A.k (A.Φ z) (A.identify z Y) W := by
  rw [K_apply,shape,project,map_add,add_apply,map_smul,smul_apply,hW,smul_zero,add_zero,
    map_neg,neg_apply]
  rfl

theorem h_apply (z Y Z : Base) :
    A.h z Y Z = A.n z ^ 2 * Y.1 * Z.1 + A.γ z Y.2 Z.2 := by
  rw [h,add_apply,add_apply,ClosedData.productForm_apply]
  change _ + (2 * A.n z ^ 2) * (Y.1 * Z.1) = _
  ring

theorem identify_generator (z : Base) :
    A.identify z (A.generator z) = N I g t u (A.Φ z) := by
  have hn : 0 < A.n z := lapse_pos (A.timelike _)
  simp [identify,generator,mul_inv_cancel₀ hn.ne']

theorem identify_screen (z : Base) (x : X) :
    A.identify z (0,x) = A.lift z x := by simp [identify]

abbrev PairList := EuclideanSpace ℝ (Fin 3 × Fin 3)
abbrev DerivativeList := EuclideanSpace ℝ (Fin 2 × Fin 3 × Fin 3)

def kEntries (z : Base) : PairList :=
  WithLp.toLp 2 fun ij => A.k (A.Φ z) (A.spatialFrame ij.1 z) (A.spatialFrame ij.2 z)

def omega (z : Base) (V : Base) (i j : Fin 3) :=
  g (A.Φ z) (A.nablaE (A.spatialFrame i) z V) (A.spatialFrame j z)

/-- The two tangential derivatives act on all nine spatial components. -/
def capGradient (F : X → PairList) (x : X) : DerivativeList :=
  WithLp.toLp 2 fun w =>
    let z : Base := (0,x)
    let a := A.axes z w.1
    let i := w.2.1
    let j := w.2.2
    fderiv ℝ F x a (i,j) - (∑ l, A.omega z (0,a) i l * F x (l,j)) -
      (∑ l, A.omega z (0,a) j l * F x (i,l))

abbrev AreaClass := Lp PairList 2 (A.area 0)
abbrev GraphPair := WithLp 1 (A.AreaClass × Lp DerivativeList 2 (A.area 0))

def core : Set A.GraphPair := {w | ∃ F : X → PairList, ContDiff ℝ ∞ F ∧
  HasCompactSupport F ∧ ⇑w.ofLp.1 =ᵐ[A.area 0] F ∧ ⇑w.ofLp.2 =ᵐ[A.area 0] A.capGradient F}

def capGraph := closure A.core
def firstSpace : Set A.AreaClass := (fun w : A.GraphPair => w.ofLp.1) '' A.capGraph

def capK (r : ℝ) (u : A.AreaClass) :=
  if 0 < r then sInf {c : ℝ | ∃ w ∈ A.capGraph,
    Interpolation.Pair.cost r (u - w.ofLp.1) w = c} else 0

open scoped Classical in
def capSize (f : X → PairList) : ℝ≥0∞ :=
  if h : MemLp f 2 (A.area 0) then
    eLpNorm (fun r : ℝ => ENNReal.ofReal (r ^ (-(1/2:ℝ))) *
      ENNReal.ofReal (A.capK r (h.toLp f))) 2 Interpolation.logMeasure
  else ⊤

def E₁ : ℝ≥0∞ := eLpNorm A.kEntries 2 A.bulk +
  eLpNorm (fun z => √(A.square (A.D A.K) z)) 2 A.bulk + A.capSize (fun x => A.kEntries (0,x))

end Data
end Curvature.Optical.Cylinder
