import Curvature.Terminal.Setting.Curvature
import Curvature.Introduction.Development.Datum.Constraints
import Curvature.Calculus.ProductDerivative.Basic
import Curvature.DivCurl.CompletedVolume
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# Terminal all-orders setting

Definition 127.1 (`st:terminal-all:setting`). The index sets for the
metric difference and the second form consist of all nine pairs.
The curvature has four full spacetime indices. Only its arguments
are expressed in the mixed normal and coordinate frame. The curvature
jet bound uses the observer metric and completed slice volume.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Harmonic (X metricMatrix laplacian)
open DivCurl (TimeOrientation MaximalVacuum)
open Calculus.ProductDerivative (Component Term)
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

abbrev Pair := Spatial × Spatial

def matrix (A : X → Block) (x : X) (i : Pair) : ℝ := A x i.1 i.2

def difference (A : X → Block) := matrix (A - 1)

def size (A K : X → Block) (r : ℝ) (s : ℕ) :=
  H (s+2) r (difference A) + H (s+1) r (matrix K)

def component (A K : X → Block) (x : X) (i : Component) := i.value A K x

abbrev Product (d : ℕ) := {m : Term // m.degree = d}

def Product.value {d : ℕ} (m : Product d) (A K : X → Block) : X → ℝ := m.val.value A K

theorem product_empty (c : Calculus.ProductDerivative.Coeff) (A K : X → Block) (x : X) :
    Product.value (d := 0) ⟨⟨c,[]⟩,rfl⟩ A K x =
      MvPolynomial.eval (fun p : Pair => (A x)⁻¹ p.1 p.2) c := by
  simp [Product.value,Calculus.ProductDerivative.Term.value,Calculus.ProductDerivative.coefficient]

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (χ : OpenPartialHomeomorph M X)

abbrev metric := metricMatrix χ (inducedField I J j g)
abbrev second := metricMatrix χ h.k

def patch (χ : OpenPartialHomeomorph M X) (r : ℝ) : Set M := χ.source ∩ χ ⁻¹' ball 0 r

include h in
theorem metric_smooth (hc : χ ∈ maximalAtlas I ∞ M) (i : Pair) :
    ContDiffOn ℝ ∞ (fun x => difference (metric (g := g) (j := j) χ) x i) χ.target :=
  (((h.spatial.chart_metric hc).smooth.clm_apply
    (contDiffOn_const (c := Sobolev.axis i.1))).clm_apply
      (contDiffOn_const (c := Sobolev.axis i.2))).sub contDiffOn_const

omit [IsManifold I ∞ M] in
theorem second_smooth (hc : χ ∈ maximalAtlas I ∞ M) (i : Pair) :
    ContDiffOn ℝ ∞ (fun x => matrix (second h χ) x i) χ.target :=
  ((h.k_coefficients_smooth hc).clm_apply (contDiffOn_const (c := Sobolev.axis i.1))).clm_apply
    (contDiffOn_const (c := Sobolev.axis i.2))

theorem chart_data (hc : χ ∈ maximalAtlas I ∞ M) :
    Calculus.ProductDerivative.Data χ.target (metric (g := g) (j := j) χ) (second h χ) :=
  ⟨χ.open_target,Harmonic.smooth_metricMatrix h.spatial hc,
    Harmonic.Buffered.smooth_k hc ((Tensor.regularOn_ofFormField_iff _).mp (h.k_smooth _)),
    (Harmonic.coordinate_metric h.spatial hc).pos⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def ambientSize (a : ℕ) (r : ℝ) : ℝ≥0∞ :=
  h.spatial.scalarLp b₀ 2 (patch χ r) (h.WLength a)

def jetSize (m : ℕ) : ℝ≥0∞ := ∑ a ∈ Finset.range (m+1), ambientSize h χ a 3

def Xsize (m : ℕ) (r : ℝ) := size (metric (g := g) (j := j) χ) (second h χ) r m
def Zsize (m : ℕ) (r : ℝ) := H m r (curvature h χ)
def Wsize (m : ℕ) (r : ℝ) := Xsize h χ m r + Zsize h χ m r

structure Setting (m : ℕ) (η : ℝ) : Prop where
  chart : χ ∈ maximalAtlas I ∞ M
  target : closedBall (0:X) 3 ⊆ χ.target
  harmonic : ∀ i : Fin 3, ∀ p ∈ χ.source, laplacian h.spatial (fun q => χ q i) p = 0
  positive_order : 1 ≤ m
  positive : 0 < η
  small : Xsize h χ 0 3 + ambientSize h χ 0 3 ≤ ENNReal.ofReal η

theorem ambientSize_finite (ht : closedBall (0:X) 3 ⊆ χ.target) (a : ℕ) :
    ambientSize h χ a 3 < ⊤ := by
  let L := χ.symm '' closedBall (0:X) 3
  have hc : IsCompact L := (isCompact_closedBall _ _).image_of_continuousOn
    (χ.continuousOn_symm.mono ht)
  have he : patch χ 3 ⊆ L := by
    intro p hp
    exact ⟨χ p,ball_subset_closedBall hp.2,χ.left_inv hp.1⟩
  let μ := h.spatial.spatialVolume b₀
  have hm : μ L < ⊤ := (h.spatial.volumeMeasure_properties b₀).2.1 _ hc
  letI : IsFiniteMeasure (μ.restrict L) := isFiniteMeasure_restrict.mpr hm.ne
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (h.continuous_WLength a).continuousOn
  have hh : MeasurableSet (α := h.spatial.spatialSpace b₀) L :=
    h.spatial.spatialVolume_borel b₀ hc.measurableSet
  have hg : Measurable (α := h.spatial.spatialSpace b₀) (h.WLength a) :=
    h.spatial.spatialVolume_measurable b₀ (h.continuous_WLength a).measurable
  have H := MemLp.of_bound (p := 2) (μ := μ.restrict L) hg.aestronglyMeasurable C
    ((ae_restrict_mem hh).mono fun _ hz => hC _ hz)
  exact (H.mono_measure (Measure.restrict_mono_set μ he)).2

variable {h χ} {m : ℕ} {η : ℝ}

theorem Setting.finite (S : Setting h χ m η) {r : ℝ} (hr : r ≤ 3) :
    jetSize h χ m < ⊤ ∧ Xsize h χ m r < ⊤ ∧ Zsize h χ m r < ⊤ ∧ Wsize h χ m r < ⊤ := by
  have hu := (closedBall_subset_closedBall hr).trans S.target
  have hx : Xsize h χ m r < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨finite_H χ.open_target hu (metric_smooth h χ S.chart) _,
      finite_H χ.open_target hu (second_smooth h χ S.chart) _⟩
  have hz : Zsize h χ m r < ⊤ := finite_H χ.open_target hu (curvature_smooth h χ S.chart) _
  exact ⟨ENNReal.sum_lt_top.mpr (fun a _ => ambientSize_finite h χ S.target a),hx,hz,
    ENNReal.add_lt_top.mpr ⟨hx,hz⟩⟩

end Curvature.Terminal
