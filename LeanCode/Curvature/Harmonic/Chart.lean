import Curvature.Geometry.SpatialNorms
import Curvature.Geometry.RicciFrames
import Curvature.Measure.Divergence.Chart
import Curvature.Measure.Coarea.Gradient
import Curvature.Sobolev.Three

/-!
# Three-dimensional harmonic charts

`st:harmonic-a:conventions`, `st:harmonic-a:chart`,
`st:harmonic-a:noncollapse` and `st:fm019-1:normalized`.
Distances between components may be infinite. The Hessian is measured
on the coordinate image using ordinary Lebesgue measure. The Ricci
norm and the noncollapse inequality use geometric volume.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

abbrev X := EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

/-- Ambient divergence applied to the gradient. -/
def laplacian (f : M → ℝ) (x : M) : ℝ := hg.divergence (gradient I g f) x

theorem laplacian_sub_const (f : M → ℝ) (c : ℝ) :
    laplacian hg (fun x => f x - c) = laplacian hg f := by
  have he : gradient I g (fun x => f x - c) = gradient I g f := by
    funext x
    unfold gradient
    by_cases h : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
    · rw [mvfderiv_fun_sub h mdifferentiableAt_const, mvfderiv_const, sub_zero]
    · have h' : ¬MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => f x - c) x := fun H => h (by
        have he : (fun y => f y - c) + (fun _ => c) = f := by funext y; simp
        rw [← he]; exact H.add (mdifferentiableAt_const (c := c)))
      rw [mvfderiv, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h',
        mfderiv_zero_of_not_mdifferentiableAt h]
      simp
  unfold laplacian
  rw [he]

def closedBall (p : M) (r : ℝ) : Set M :=
  {z | 0 ≤ r ∧ hg.edist p z ≤ ENNReal.ofReal r}

theorem closedBall_closed [T2Space M] (p : M) (r : ℝ) : IsClosed (closedBall hg p r) := by
  letI : EMetricSpace M := hg.emetric
  by_cases hr : 0 ≤ r
  · have he : closedBall hg p r = Metric.closedEBall p (ENNReal.ofReal r) := by
      ext z
      rw [Metric.mem_closedEBall, hg.emetric_edist, hg.edist_comm]
      exact and_iff_right hr
    rw [he]
    exact Metric.isClosed_closedEBall
  · simp [closedBall,hr]

def Flat : Prop := ∀ p : M, ∀ u v w, hg.mixed p u v w = 0

def metricMatrix (χ : OpenPartialHomeomorph M X) (g : BilinearField I M)
    (y : X) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => Atlas.coefficients χ g y (Sobolev.axis i) (Sobolev.axis j)

/-- Full square sum over two metric slots and two ordered derivative slots. -/
def hessianSize (χ : OpenPartialHomeomorph M X) (g : BilinearField I M) (y : X) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ a : Fin 3, ∑ b : Fin 3,
    Sobolev.directional [Sobolev.axis a, Sobolev.axis b]
      (fun z => metricMatrix χ g z i j) y ^ 2)

def hessianNorm (χ : OpenPartialHomeomorph M X) (g : BilinearField I M) : ℝ≥0∞ :=
  eLpNorm (hessianSize χ g) 2 (volume.restrict χ.target)

/-- All inequalities refer to the same chart with its full prescribed source. -/
structure IsHarmonicChart (p : M) (r ε : ℝ) (χ : OpenPartialHomeomorph M X) : Prop where
  positive : 0 < r
  tolerance : ε ∈ Ioo (0 : ℝ) (1 / 10)
  atlas : χ ∈ maximalAtlas I ∞ M
  source : χ.source = hg.spatialBall p r
  centered : χ p = 0
  harmonic : ∀ i : Fin 3, ∀ x ∈ χ.source, laplacian hg (fun z => χ z i) x = 0
  comparison : ∀ y ∈ χ.target, ∀ v : X,
    Real.exp (-ε) * ‖v‖ ^ 2 ≤ Atlas.coefficients χ g y v v ∧
    Atlas.coefficients χ g y v v ≤ Real.exp ε * ‖v‖ ^ 2
  finite : hessianNorm χ g < ⊤
  bound : ENNReal.ofReal (Real.sqrt r) * hessianNorm χ g ≤ ENNReal.ofReal ε

def radius (ε : ℝ) (p : M) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ χ : OpenPartialHomeomorph M X, ⨆ _ : IsHarmonicChart hg p r ε χ, ENNReal.ofReal r

theorem radius_ge {p : M} {r ε : ℝ} {χ : OpenPartialHomeomorph M X}
    (h : IsHarmonicChart hg p r ε χ) : ENNReal.ofReal r ≤ radius hg ε p :=
  le_iSup_of_le r (le_iSup_of_le χ (le_iSup_of_le h le_rfl))

theorem radius_empty (ε : ℝ) (p : M) (h : ∀ r χ, ¬IsHarmonicChart hg p r ε χ) :
    radius hg ε p = 0 := by
  exact le_antisymm (iSup_le fun r => iSup_le fun χ => iSup_le fun he => (h r χ he).elim) zero_le

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def volumeMeasure : Measure M := hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)

def ricci (x : M) : Tensor (TangentSpace I x) 0 2 :=
  letI := tangent_finite I x
  (Tensor.covariantEquiv _ 2).symm (hg.ricciJet 0 x).toMultilinearMap

def ricciSize (U : Set M) : ℝ≥0∞ :=
  eLpNorm (fun x => hg.tensorNorm (ricci hg x)) 2 ((volumeMeasure hg).restrict U)

def Noncollapse (p : M) (R v : ℝ) : Prop :=
  0 < R ∧ 0 < v ∧ ∀ q : M, ∀ s ∈ Ioc (0 : ℝ) (2 * R),
    hg.spatialBall q s ⊆ hg.spatialBall p (2 * R) →
      ENNReal.ofReal (v * s ^ 3) ≤ volumeMeasure hg (hg.spatialBall q s)

universe u

/-- The hypothesis at unit scale ranges over arbitrary connected carriers. -/
def Normalized (v ε c : ℝ) : Prop :=
  ε ∈ Ioo (0 : ℝ) (1 / 10) ∧ 0 < v ∧ 0 < c ∧
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace X N] [IsManifold I ∞ N]
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    [MeasurableSpace N] [BorelSpace N] (g : BilinearField I N) (hg : IsRiemannian I g) (o : N),
    IsCompact (closedBall hg o 2) → ricciSize hg (hg.spatialBall o 2) ≤ 1 →
    Noncollapse hg o 1 v → ENNReal.ofReal c ≤ radius hg ε o

end Curvature.Harmonic
