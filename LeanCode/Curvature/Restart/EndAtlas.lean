import Curvature.Restart.EndAtlas.Coordinates
import Curvature.Restart.EndAtlas.Shell

/-!
# A fixed end in the normal labels

Proposition `st:main:end-atlas`. Use the extended radial chart
on the compact shell and the original weighted classes on the
outer tail. A single time window includes both attained endpoints.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.EndAtlas
open Harmonic (X metricMatrix)
open Weighted (exterior vol)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open Weighted (MemWeighted)

theorem inverse_eq (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))
    (s : ↥(univ : Set J)) (x : exterior 1) :
    ((endAtlas d A hr Ψ).homeo.symm (s,x)).val =
      F (s.val.val,A.Φ.symm (Ψ.chart.symm x.val)) := rfl

theorem inverse_slice (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))
    (s : ↥(univ : Set J)) (x : exterior 1) :
    (endAtlas d A hr Ψ).inverse s x =
      d.slice s.val (A.Φ.symm (Ψ.chart.symm x.val)) :=
  Subtype.ext ((endAtlas d A hr Ψ).inverse_val s x)

theorem regular (hd : d.Smooth) {χ : OpenPartialHomeomorph D.M X}
    (hχ : χ ∈ maximalAtlas S ∞ D.M) {r : ℝ} (hh : (exterior r : Set X) ⊆ χ.target) :
    Shell.Regular J.carrier r (metric d χ) ∧ Shell.Regular J.carrier r (second d χ) := by
  have hs : J.carrier ×ˢ (exterior r : Set X) ⊆ J.carrier ×ˢ χ.target :=
    Set.prod_mono Subset.rfl hh
  constructor
  · intro i j
    exact (((d.labelJoint hd χ hχ i j).1).mono hs).sub
      (contDiffOn_const (c := (1 : Shell.Mat) i j))
  · intro i j
    exact (d.labelJoint hd χ hχ i j).2.1.mono hs

variable {b : ℝ}
    (hd : d.Smooth) (hb : 0 < b) (hJ : J.carrier = Icc 0 b)
    (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))
    (hm : ∀ s : J, MemWeighted (exterior r) 2 (-1/2) (metric d A.Φ s.val))
    (hk : ∀ s : J, MemWeighted (exterior r) 1 (-3/2) (second d A.Φ s.val))
    (hc : Continuous (fun s : J => ((hm s).toHs ℝ,(hk s).toHs ℝ)))

include hd hb hJ hm hk hc

theorem weighted : (endAtlas d A hr Ψ).WeightedContinuous := by
  have hu : UniqueDiffOn ℝ J.carrier := by rw [hJ]; exact uniqueDiffOn_Icc hb
  obtain ⟨hm₀,hk₀⟩ := regular d hd A.atlas
    (show (exterior r : Set X) ⊆ A.Φ.target from fun _ hx => A.target.symm.le (hr.trans hx))
  obtain ⟨hm₁,hk₁⟩ := regular d hd (A.wide_atlas Ψ) (A.wide_target hr Ψ).symm.le
  have me (s : ℝ) (_ : s ∈ J.carrier) :
      EqOn (metric d (A.wideChart Ψ) s) (metric d A.Φ s) (exterior (r+1+1)) :=
    fun _ hx => congrArg (· - (1:Shell.Mat)) (A.matrix_fixed hr Ψ (d.product.metric s) hx)
  have ke (s : ℝ) (_ : s ∈ J.carrier) :
      EqOn (second d (A.wideChart Ψ) s) (second d A.Φ s) (exterior (r+1+1)) :=
    A.matrix_fixed hr Ψ _
  have mg := Shell.patch (A := (endAtlas d A hr Ψ).metricArray)
    hu hm₀ hm₁ me (fun s _ hx => metric_apply d A hr Ψ s hx) hm hc.fst
  have kg := Shell.patch (A := (endAtlas d A hr Ψ).secondArray)
    hu hk₀ hk₁ ke (fun s _ hx => second_apply d A hr Ψ s hx) hk hc.snd
  exact (endAtlas d A hr Ψ).weightedContinuous_iff.mpr ⟨mg.1,kg.1,mg.2,kg.2⟩

include hr Ψ in
theorem admissible : d.Admissible :=
  fun s => ⟨⟨univ,⟨s,mem_univ _⟩,ordConnected_univ,isOpen_univ⟩,mem_univ _,
    endAtlas d A hr Ψ,weighted d hd hb hJ A hr Ψ hm hk hc⟩

omit hm hk hc in
include hr Ψ in
theorem of_path {C : ℝ} (hp : Exterior.Path J.carrier r
    (fun s => metricMatrix A.Φ (d.product.metric s)) (second d A.Φ) C) :
    (endAtlas d A hr Ψ).WeightedContinuous ∧ d.Admissible := by
  let m := fun s : J => hp.metric s.val s.property
  let k := fun s : J => hp.second s.val s.property
  exact ⟨weighted d hd hb hJ A hr Ψ m k hp.continuous,
    admissible d hd hb hJ A hr Ψ m k hp.continuous⟩

end Curvature.Restart.EndAtlas
