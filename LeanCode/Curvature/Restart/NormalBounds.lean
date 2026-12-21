import Curvature.Restart.NormalBounds.Closed
import Curvature.Restart.NormalBounds.Weights
import Curvature.ClassicalLapse.InitialCharts

/-!
# Uniform chart estimates in the initial normal labels

Lemma 133.16 (`st:fd204-2:normal-bounds`). One chart system and
one set of constants serve all developments with the given upper
bounds. The norms are controlled on the half-open interval. Only
the individual continuity argument uses the optional terminal face.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix volumeMeasure)
open Temporal (Leaf)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant tensorSize)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index exterior)
open Sobolev (classicalGradient)
open Restart.NormalBounds (ChartBound U)

local notation "S" => 𝓘(ℝ,X)
universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth)
open Restart.NormalBounds (W L Λ smaller tail spatialCost)
open ClassicalLapse (chartArray)
open Weighted (MemWeighted MemSobolev unweightedNorm)

variable (H : EndData D)
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k))
    {b b' κ : ℝ} {A : ℕ → ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j))

/-- The spatial estimates and the individual continuous end path.
The chart domains do not depend on b, the development, or the order. -/
structure NormalBounds (C : InitialCharts H) (b b' κ : ℝ) (A : ℕ → ℝ) : Prop where
  end_metric : ∀ r ∈ Ico 0 b,
    Green.Comparison (d.product.metric r) H.Φ H.Φ.source (Λ H b' κ)
  chart : ∀ r ∈ Ico 0 b, ChartBound C.A (d.product.metric r) (d.product.second d.space r)
    (d.labelLapse r) (U C b' κ A)
  cover : ∀ x : D.M, ∃ i, x ∈ (smaller C.A i).source
  atlas : ∀ i, smaller C.A i ∈ maximalAtlas S ∞ D.M
  pointwise : ∀ r ∈ Ico 0 b, ∀ i,
    Green.Comparison (d.product.metric r) (smaller C.A i) (smaller C.A i).source (L C b' κ) ∧
    ∀ m, ∀ x ∈ (smaller C.A i).target,
      ‖Restart.D m (chartArray (smaller C.A i) (d.product.metric r)) x‖ ≤
        spatialCost (L C b' κ) (U C b' κ A) m ∧
      ‖Restart.D m (chartArray (smaller C.A i) (d.product.second d.space r)) x‖ ≤
        3^((m:ℝ)/2) * arrayConstant * U C b' κ A (m+2)
  ordinary : ∀ r ∈ Ico 0 b, ∀ q,
    let V := exterior (tail H)
    let G := classicalGradient (chartArray H.Φ (d.product.metric r))
    let P := chartArray H.Φ (d.product.second d.space r)
    MemSobolev V q G ∧ MemSobolev V q P ∧
      unweightedNorm V q G + unweightedNorm V q P ≤ ENNReal.ofReal (U C b' κ A q)
  weighted : Restart.Exterior.Path J.carrier (tail H) (d.endG H) (d.endK H) (W C b' κ A)
  closed : J.carrier = Icc 0 b →
    d.Admissible ∧ ∃ a : d.space.EndAtlas univ, a.WeightedContinuous

include hd hω hσ hb hκ hA hk hp in
theorem normal_bounds (C : InitialCharts H)
    (hJ : J.carrier = Ico 0 b ∨ J.carrier = Icc 0 b) (hbb : b ≤ b') :
    NormalBounds d H C b b' κ A := by
  have hs : Ico 0 b ⊆ J.carrier := by
    rcases hJ with he|he
    · exact he.ge
    · exact Ico_subset_Icc_self.trans he.ge
  have hw := d.normal_weighted hd C hb hJ hbb hκ hA hk hp hω hσ
  exact ⟨fun r hr => d.end_comparison_of_le hd H hb hs hκ hk hr.1 hr.2 hbb,
    fun r hr => (d.normal_chart hd C hb hs hbb hκ hA hk hp hr).1,
    Restart.NormalBounds.finite_cover C.A,Restart.NormalBounds.smaller_atlas C.A,
    fun r hr => d.normal_cover hd C hb hs hbb hκ hA hk hp hr,
    fun r hr => d.normal_ordinary hd C hb hs hbb hκ hA hk hp hr,hw,
    fun hc => d.closed_of_path hd H hb hc hw⟩

theorem closed_end_atlas (hd : d.Smooth) (H : EndData D)
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k))
    (hb : 0 < b) (hJ : J.carrier = Icc 0 b) (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j)) :
    d.Admissible ∧ ∃ a : d.space.EndAtlas univ, a.WeightedContinuous := by
  obtain ⟨C⟩ := H.initial_charts
  exact d.closed_of_path hd H hb hJ
    (d.normal_weighted hd C hb (Or.inr hJ) le_rfl hκ hA hk hp hω hσ)

def kineticSup (b : ℝ) :=
  ⨆ s : J, ⨆ _ : s.val < b, tensorSize (d.product.riemannian d.space s) ⊤
    (Tensor.ofFormField (d.product.second d.space s.val))

def orderSup (b : ℝ) (j : ℕ) :=
  ⨆ s : J, ⨆ _ : s.val < b, (d.labelledDatum s).P j

include hd hω hσ hb in
theorem normal_bounds_of_finite (C : InitialCharts H)
    (hJ : J.carrier = Ico 0 b ∨ J.carrier = Icc 0 b)
    (hk : d.kineticSup b < ⊤) (hp : ∀ j, d.orderSup b j < ⊤) :
    NormalBounds d H C b b (d.kineticSup b).toReal (fun j => (d.orderSup b j).toReal) := by
  refine d.normal_bounds hd H hω hσ hb ENNReal.toReal_nonneg
    (fun _ => ENNReal.toReal_nonneg) ?_ ?_ C hJ le_rfl
  · intro s hs
    rw [ENNReal.ofReal_toReal hk.ne]
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  · intro s hs j
    rw [ENNReal.ofReal_toReal (hp j).ne]
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)

end Curvature.Development
