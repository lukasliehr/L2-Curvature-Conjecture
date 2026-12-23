import Curvature.Introduction.Propagation.Local.Cut

/-!
# Smooth admissible normalized maximal developments with their carriers

Both main theorems concern a smooth admissible normalized maximal development of a labelled datum
over a forward clock interval (Definitions `st:main:development` and `st:main:admissible`). The
record `SmoothDevelopment` contains its spacetime and the model of the spacetime, so these can be
quantified. The abbreviations are the leaf quantities of the two theorems. The cut at a positive
time of the interval is a closed development of the same datum with the same leaf quantities.
-/

open Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature
open Harmonic (X)
open Propagation (CutDevelopment)
open TimeCut (Cut restricted leafCharts leafManifold)
open Time.Forward (closedPrefix closedPrefix_subset)

local notation "S" => 𝓘(ℝ,X)

universe u v w z

set_option linter.checkUnivs false in
/-- A smooth admissible normalized maximal development of the labelled datum `D` over a forward
clock interval `J`. The spacetime `M` with its metric `g`, the clock `t`, the initial embedding `ι`
of the labels and the normal product `F` are fields, as is the model `I` of `M`. -/
structure SmoothDevelopment (D : MaximalData.{u}) where
  E : Type v
  H : Type w
  M : Type z
  [normed : NormedAddCommGroup E]
  [real : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [model : TopologicalSpace H]
  [topology : TopologicalSpace M]
  [charts : ChartedSpace H M]
  I : ModelWithCorners ℝ E H
  [manifold : IsManifold I ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  [measurable : MeasurableSpace M]
  [borel : BorelSpace M]
  J : Time.Forward
  g : BilinearField I M
  t : M → ℝ
  ι : D.M → M
  F : ℝ × D.M → M
  [slices : ∀ s : J, ChartedSpace X (Temporal.Leaf J.toDomain t s)]
  [sliceSmooth : ∀ s : J, IsManifold S ∞ (Temporal.Leaf J.toDomain t s)]
  dev : Development D I J g t ι F
  clock : dev.Smooth
  admissible : dev.Admissible

namespace SmoothDevelopment

attribute [instance] normed real finite model topology charts manifold hausdorff countable
  measurable borel slices sliceSmooth

variable {D : MaximalData.{u}} (𝒟 : SmoothDevelopment.{u,v,w,z} D)

/-- `N_j(s)`: the `L²` norm on the full leaf at time `s` of the ambient tensor `𝐃ʲ𝐑`, with all
`j+4` slots contracted by the positive observer metric of the unit normal. -/
abbrev N (j : ℕ) (s : 𝒟.J) : ℝ≥0∞ := 𝒟.dev.space.observerSize s j

/-- The `L²` norm of `∇k` on the full leaf at time `s`. -/
abbrev derivativeSize (s : 𝒟.J) : ℝ≥0∞ := 𝒟.dev.space.secondDerivativeSize s

/-- The volume radius of the full leaf at time `s`, at scale one. -/
abbrev radius (s : 𝒟.J) : ℝ≥0∞ := 𝒟.dev.radius s

/-- The observer sum `H_m(s)` is the sum of the norms `N_j(s)`, `j ≤ m`. -/
theorem sum_N (m : ℕ) (s : 𝒟.J) : ∑ j ∈ Finset.range (m+1), 𝒟.N j s = 𝒟.dev.H s m := rfl

theorem N_zero (s : 𝒟.J) : 𝒟.N 0 s = 𝒟.dev.H s 0 := (𝒟.dev.space.H_zero s).symm

/-- A development over the closed interval `[0,b]` on the half-space model. -/
def ofCut {b : ℝ} (P : CutDevelopment.{u,z} D b) : SmoothDevelopment.{u,0,0,z} D where
  E := EuclideanSpace ℝ (Fin 4)
  H := TimeCut.Half
  M := P.Y
  I := 𝓡∂ 4
  J := P.J
  g := P.g
  t := P.t
  ι := P.ι
  F := P.F
  dev := P.dev
  clock := P.clock
  admissible := P.admissible

/-- The closed cut at a positive time `b` of the interval, with all leaf quantities unchanged. -/
theorem closed_cut (b : 𝒟.J) (hb : 0 < b.val) :
    ∃ P : CutDevelopment.{u,z} D b.val, ∀ (s : P.J) (r : 𝒟.J), s.val = r.val →
      (∀ m, P.dev.H s m = 𝒟.dev.H r m) ∧
      P.dev.space.secondDerivativeSize s = 𝒟.derivativeSize r ∧ P.dev.radius s = 𝒟.radius r := by
  let K := closedPrefix b hb
  let hK := closedPrefix_subset b hb
  let C := TimeCut.restrict 𝒟.dev.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := 𝒟.t) (K := K.toDomain) (J := 𝒟.J.toDomain) hK
  letI := leafManifold (t := 𝒟.t) (K := K.toDomain) (J := 𝒟.J.toDomain) hK
  obtain ⟨hd,ha,_,hh⟩ := 𝒟.dev.closed_prefix 𝒟.clock 𝒟.admissible b hb
  let P : CutDevelopment.{u,z} D b.val := {
    Y := Cut 𝒟.t K.toDomain
    J := K
    carrier := rfl
    t := restricted 𝒟.t K.toDomain
    g := C.metric 𝒟.g
    ι := 𝒟.dev.cutInitial K
    F := 𝒟.dev.product.restrict (K := K.toDomain) hK
    dev := 𝒟.dev.restrict (K := K) hK
    clock := hd
    admissible := ha }
  refine ⟨P,fun s r he => ?_⟩
  obtain rfl : r = K.inclusion hK s := Subtype.ext he.symm
  exact hh s

end SmoothDevelopment
end Curvature
