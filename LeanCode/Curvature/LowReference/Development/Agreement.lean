import Curvature.LowReference.Development.Orientation
import Curvature.LowReference.Development.Restriction

/-!
# Selected products in the original labels

Definition `st:low-reference:development`, item 3. In the original labels the restriction of a
selected product to `[0,s]` has the old product, fibres, leaf tensors, frame, potential and phases,
with the same constants of the coefficient bounds and of the chart comparison and with the
intersected framed intervals. On `[0,S)` the development has its admissible cut, and every positive
compact prefix is selected.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

open Angular (Sphere)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.NormalData (Sign plus minus)
open Restart.GraphSlab (interval)
open Strategy (Pair Slab)
open Terminal (ChartComparison InputChoices PreparedInput components)
open TimeCut (Cut restricted)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v w

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

/-- The input of a selected product: the pair `(g₀,k₀)(x) = (g_o(4x),4k_o(4x))` of the joined pair,
its size `d` as the sum of the weighted norms over the multi-indices, the seed, which is affine at
zero input size, and the initial values `p_-(x,ω) = U(x,ω)`, `p_+(x,ω) = -U(x,-ω)`. -/
theorem input_data (D : PreparedInput P) :
    (components D.metric = D.g₀ ∧ components D.second = D.k₀) ∧
    (∀ x, D.g₀ x = D.joinedMetric ((4:ℝ) • x) ∧ D.k₀ x = (4:ℝ) • D.joinedSecond ((4:ℝ) • x)) ∧
    ENNReal.ofReal D.d = D.weightedSize 0 ∧
    (D.ε = 0 → ∀ x θ, D.U (x,θ) = inner ℝ x θ.val) ∧
    ∀ x θ, D.phase minus (x,θ) = D.U (x,θ) ∧ D.phase plus (x,θ) = -D.U (x,-θ) :=
  ⟨D.components_eq,fun x => ⟨(D.pairs x).1,(D.pairs x).2.1⟩,D.ofReal_d,fun h => (D.U_zero h).1,
    fun x θ => ⟨D.phase_minus x θ,D.phase_plus x θ⟩⟩

/-- Two selected products for one input agree on `[0,s]` in the original labels: they have the same
lapse, metric, frame, potential and signed phases. -/
structure Agrees {N : BufferNumbers} {D : PreparedInput P} {a b : ℝ}
    (R : SelectedProduct.{u} N D a) (R' : SelectedProduct.{v} N D b) (s : ℝ) : Prop where
  lapse : EqOn R'.product.n R.product.n (Optical.Lapse.slab s)
  metric : EqOn R'.product.g R.product.g (Optical.Lapse.slab s)
  frame : EqOn R'.product.frame R.product.frame (Optical.Lapse.slab s)
  potential : ∀ b, ∀ z ∈ Optical.Lapse.slab s, R'.B b (R'.F z) = R.B b (R.F z)
  phases : ∀ σ, ∀ z ∈ Optical.Lapse.slab s, ∀ θ,
    R'.phases.u σ (z.1,z.2,θ) = R.phases.u σ (z.1,z.2,θ)

/-- The half-open interval `[0,S)`. -/
def halfOpen {S : ℝ} (hS : 0 < S) : Time.Forward where
  carrier := Ico 0 S
  connected := ordConnected_Ico
  proper := ⟨0,⟨le_rfl,hS⟩,S/2,⟨(half_pos hS).le,half_lt_self hS⟩,half_pos hS⟩
  zero := ⟨le_rfl,hS⟩
  nonneg _ h := h.1
  positive := ⟨S/2,⟨(half_pos hS).le,half_lt_self hS⟩,half_pos hS⟩

section Agrees

variable {N : BufferNumbers} {D : PreparedInput P} {a b e : ℝ} {R : SelectedProduct.{u} N D a}
    {R' : SelectedProduct.{v} N D b} {R'' : SelectedProduct.{w} N D e} {s : ℝ}

theorem Agrees.mono (h : Agrees R R' s) {r : ℝ} (hr : r ≤ s) : Agrees R R' r := by
  have hs : Optical.Lapse.slab r ⊆ Optical.Lapse.slab s := Strategy.Provisional.slab_subset hr
  exact ⟨h.lapse.mono hs,h.metric.mono hs,h.frame.mono hs,
    fun b z hz => h.potential b z (hs hz),fun σ z hz => h.phases σ z (hs hz)⟩

theorem Agrees.symm (h : Agrees R R' s) : Agrees R' R s :=
  ⟨h.lapse.symm,h.metric.symm,h.frame.symm,fun b z hz => (h.potential b z hz).symm,
    fun σ z hz θ => (h.phases σ z hz θ).symm⟩

theorem Agrees.trans (h : Agrees R R' s) (h' : Agrees R' R'' s) : Agrees R R'' s :=
  ⟨h'.lapse.trans h.lapse,h'.metric.trans h.metric,h'.frame.trans h.frame,
    fun b z hz => (h'.potential b z hz).trans (h.potential b z hz),
    fun σ z hz θ => (h'.phases σ z hz θ).trans (h.phases σ z hz θ)⟩

end Agrees

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)
    {s : ℝ} (h₀ : 0 < s) (hs : s ≤ a)

/-- The restricted parametrization is the old one. -/
theorem restrict_point {z : Bel.ChartPoint} (hz : z ∈ Optical.Lapse.slab s) :
    R.slab.inc h₀ hs ((R.restrict h₀ hs).F z) = R.F z :=
  R.development.product.restrict_val (K := (interval h₀).toDomain)
    (cut_carrier R.positive h₀ hs) hz.1 z.2

/-- The restricted label map is the old one. -/
theorem restrict_labelMap (q : (R.restrict h₀ hs).M) :
    (R.restrict h₀ hs).labelMap q = R.labelMap (R.slab.inc h₀ hs q) := by
  obtain ⟨ht,hq⟩ := (R.restrict h₀ hs).product_identities.1 q
  have h := R.restrict_point h₀ hs (z := ((R.restrict h₀ hs).t q,(R.restrict h₀ hs).labelMap q))
    ⟨ht,mem_univ _⟩
  rw [hq] at h
  rw [h]
  exact ((R.product_identities.2.1 _ ⟨ht.1,ht.2.trans hs⟩ _).2).symm

/-- The labels of the initial leaf are the restricted ones. -/
theorem restrict_label : (R.restrict h₀ hs).label = R.slab.restrictLabels R.label h₀ hs := by
  refine Diffeomorph.ext fun x => (R.slab.label h₀ hs).injective (Subtype.ext ?_)
  have h₁ : ((R.slab.label h₀ hs) ((R.restrict h₀ hs).label x)).val = R.ι x :=
    congrArg (R.slab.inc h₀ hs) ((R.restrict h₀ hs).label_val x)
  have h₂ : (R.slab.label h₀ hs) (R.slab.restrictLabels R.label h₀ hs x) = R.label x :=
    (R.slab.label h₀ hs).apply_symm_apply (R.label x)
  exact h₁.trans ((R.label_val x).symm.trans (congrArg Subtype.val h₂.symm))

/-- The full fibres are unchanged: the leaf identification preserves the metric and the second form
and takes the corestrictions `X_r` of the restricted product to those of the product. -/
theorem restrict_fibres (r : (R.slab.restrict h₀ hs).J) :
    inducedField S₃ S₃ (R.slab.leaf h₀ hs r) (R.slab.h (R.slab.instant h₀ hs r)) =
      (R.slab.restrict h₀ hs).h r ∧
    inducedField S₃ S₃ (R.slab.leaf h₀ hs r) (R.slab.k (R.slab.instant h₀ hs r)) =
      (R.slab.restrict h₀ hs).k r ∧
    ∀ x, (R.slab.leaf h₀ hs r ((R.restrict h₀ hs).development.slice r x)).val = R.F (r,x) :=
  ⟨R.slab.leaf_metric h₀ hs r,R.slab.leaf_second h₀ hs r,
    fun x => R.restrict_point h₀ hs (z := (r.val,x)) ⟨r.property,mem_univ _⟩⟩

/-- **Definition** `st:low-reference:development`, item 3. In the original labels the restriction to
`[0,s]` agrees with the product on `[0,s]`. -/
theorem restrict_agrees : Agrees R (R.restrict h₀ hs) s where
  lapse := (R.restrict_prefix h₀ hs).n
  metric := (R.restrict_prefix h₀ hs).g
  frame := (R.restrict_prefix h₀ hs).frame
  potential b _ hz := congrArg (R.B b) (R.restrict_point h₀ hs hz)
  phases _ _ _ _ := rfl

/-- The coefficient paths, comparisons, lapse bounds and tails restrict with the same constants. -/
theorem restrict_coefficients {Λ ν : ℝ}
    (h : CrossingCoefficients R.development (Diffeomorph.refl S₃ X ∞) 0 a Λ ν) :
    CrossingCoefficients (R.restrict h₀ hs).development (Diffeomorph.refl S₃ X ∞) 0 s Λ ν :=
  crossing_cut R.framed h₀ hs h

/-- The phase charts and their comparison are unchanged at every retained time and angle. -/
theorem restrict_comparison {C : ℝ} (h : ChartComparison R.phases C) :
    ChartComparison (R.restrict h₀ hs).phases C :=
  comparisonPrefix (labels_prefix R.framed h₀ hs) h

/-- The framed intervals which meet `[0,s)` are retained up to `s`, with the same Fermi frames and
logarithms. -/
theorem restrict_intervals (j : Fin R.framed.cover.N) (hj : R.framed.cover.left j < s) :
    ∃ i, (R.restrict h₀ hs).framed.cover.left i = R.framed.cover.left j ∧
      (R.restrict h₀ hs).framed.cover.right i = min (R.framed.cover.right j) s ∧
      ((R.restrict h₀ hs).framed.cover.interval i).F = (R.framed.cover.interval j).F ∧
      ((R.restrict h₀ hs).framed.cover.interval i).φ = (R.framed.cover.interval j).φ :=
  cut_intervals R.framed h₀ hs j hj

/-- **Definition** `st:low-reference:development`, item 3, on `[0,S)`, `0 < S ≤ a`. The cut of the
development at `[0,S)` is a smooth admissible normalized maximal development. Every positive compact
prefix `[0,s]`, `s < S`, is selected with the fields of the product, and its points in the labels
are those of the cut. -/
theorem half_open {S : ℝ} (hS : 0 < S) (hSa : S ≤ a) :
    let hK : (halfOpen hS).carrier ⊆ (interval R.positive).carrier :=
      fun _ h => ⟨h.1,h.2.le.trans hSa⟩
    let C := TimeCut.restrict R.development.space (K := (halfOpen hS).toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := R.t) (K := (halfOpen hS).toDomain)
      (J := (interval R.positive).toDomain) hK
    letI := TimeCut.leafManifold (t := R.t) (K := (halfOpen hS).toDomain)
      (J := (interval R.positive).toDomain) hK
    (R.development.restrict (K := halfOpen hS) hK).Smooth ∧
      (R.development.restrict (K := halfOpen hS) hK).Admissible ∧
      ∀ s (h₀ : 0 < s) (h : s < S), Agrees R (R.restrict h₀ (h.le.trans hSa)) s ∧
        ∀ z ∈ Optical.Lapse.slab s,
          R.slab.inc h₀ (h.le.trans hSa) ((R.restrict h₀ (h.le.trans hSa)).F z) =
            (R.development.product.restrict (K := (halfOpen hS).toDomain) hK z).val := by
  intro hK C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := R.t) (K := (halfOpen hS).toDomain)
    (J := (interval R.positive).toDomain) hK
  letI := TimeCut.leafManifold (t := R.t) (K := (halfOpen hS).toDomain)
    (J := (interval R.positive).toDomain) hK
  refine ⟨R.development.smooth_restrict (K := halfOpen hS) hK R.framed.smooth,
    R.framed.admissible.restrict (K := halfOpen hS) hK,
    fun s h₀ h => ⟨R.restrict_agrees h₀ _,fun z hz => (R.restrict_point h₀ _ hz).trans ?_⟩⟩
  exact (R.development.product.restrict_val (K := (halfOpen hS).toDomain) hK
    ⟨hz.1.1,hz.1.2.trans_lt h⟩ z.2).symm

end SelectedProduct

end Curvature.LowReference.Selected
