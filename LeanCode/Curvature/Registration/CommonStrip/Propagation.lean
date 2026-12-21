import Curvature.Introduction.Development.Basic
import Curvature.Registration.ProductIsometry.Closure

/-!
# Propagation of agreement on each common closed prefix

For `st:zp-s030:strip`, use continuous induction with a separate
restart at zero. At a positive time q, agreement up to q identifies
the time derivatives at q within [0,q]. The positive rates then
identify the second forms in exactly the original spatial labels.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature

namespace Time.Forward

variable (J K : Forward)

theorem common_positive : ∃ r ∈ J.carrier ∩ K.carrier, 0 < r := by
  obtain ⟨a,ha,ha'⟩ := J.positive
  obtain ⟨b,hb,hb'⟩ := K.positive
  have hp := lt_min ha' hb'
  exact ⟨min a b,⟨J.connected.out J.zero ha ⟨hp.le,min_le_left _ _⟩,
    K.connected.out K.zero hb ⟨hp.le,min_le_right _ _⟩⟩,hp⟩

/-- Neither common endpoint needs to be selected by a supremum. -/
def common : Forward where
  carrier := J.carrier ∩ K.carrier
  connected := J.connected.inter K.connected
  proper := ⟨0,⟨J.zero,K.zero⟩,J.common_positive K⟩
  zero := ⟨J.zero,K.zero⟩
  nonneg := inter_subset_left.trans J.nonneg
  positive := J.common_positive K

theorem common_left : (J.common K).carrier ⊆ J.carrier := inter_subset_left
theorem common_right : (J.common K).carrier ⊆ K.carrier := inter_subset_right

end Time.Forward

namespace Development
open Harmonic (X metricMatrix)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {D : MaximalData}

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development D I' J' g' t' ι' F')

def sameProductAt (r : ℝ) : Prop :=
  d.product.metric r = d'.product.metric r ∧ ∀ x, d.product.rate x r = d'.product.rate x r

theorem sameProductAt_closed {R : ℝ} (hR : R ∈ (J.common J').carrier) :
    IsClosed ({r | d.sameProductAt d' r} ∩ Icc 0 R) := by
  let A := {r | d.sameProductAt d' r} ∩ Icc 0 R
  have hc : closure A ⊆ Icc 0 R := closure_minimal inter_subset_right isClosed_Icc
  have h₁ := hc.trans (J.connected.out J.zero hR.1)
  have h₂ := hc.trans (J'.connected.out J'.zero hR.2)
  have he := d.product.coefficients_closure d'.product d.space d'.space h₁ h₂
    (subset_closure (s := A)) Subset.rfl (fun _ hs => hs.1)
  exact isClosed_of_closure_subset (fun r hr => ⟨he r hr,hc hr⟩)

theorem second_of_prefix {q : ℝ} (hq : q ∈ (J.common J').carrier)
    (he : ∀ r ∈ Icc 0 q, d.sameProductAt d' r) :
    d.product.second d.space q = d'.product.second d'.space q := by
  rcases (mem_Ici.mp ((J.common J').nonneg hq)).eq_or_lt with rfl|hpos
  · exact d.initial_second.trans d'.initial_second.symm
  have ha := J.connected.out J.zero hq.1
  have hb := J'.connected.out J'.zero hq.2
  have hp : q ∈ Icc 0 q := right_mem_Icc.mpr hpos.le
  apply Temporal.Parametrization.forms_equal
  intro χ hχ y hy i j
  have hd : EqOn (fun s => d.product.G χ (s,y) i j)
      (fun s => d'.product.G χ (s,y) i j) (Icc 0 q) :=
    fun s hs => congrArg (fun a => metricMatrix χ a y i j) (he s hs).1
  have hl := (d.product.metric_time d.space hχ (z := (q,y)) ⟨hq.1,hy⟩ i j).mono ha
  have hr := ((d'.product.metric_time d'.space hχ (z := (q,y)) ⟨hq.2,hy⟩ i j).mono hb).congr
    hd (hd hp)
  have heq := (hl.derivWithin (uniqueDiffOn_Icc hpos q hp)).symm.trans
    (hr.derivWithin (uniqueDiffOn_Icc hpos q hp))
  have hn : 0 < d.product.n χ (q,y) :=
    (d.product.rate_positive d.space (χ.symm y)).positive q hq.1
  have he' : d.product.n χ (q,y) = d'.product.n χ (q,y) := (he q hp).2 (χ.symm y)
  rw [← he'] at heq
  exact mul_left_cancel₀ (by positivity : -2 * d.product.n χ (q,y) ≠ 0) heq

/-- A restart only uses the two spatial forms. At time zero it
supplies the common lapse needed to start the closed-set argument. -/
theorem propagate {R : ℝ} (hR : R ∈ (J.common J').carrier) (hpos : 0 < R)
    (step : ∀ q ∈ Ico 0 R,
      d.product.metric q = d'.product.metric q →
      d.product.second d.space q = d'.product.second d'.space q →
      ∃ δ ∈ Ioo 0 (R-q), ∀ r ∈ Icc q (q+δ), d.sameProductAt d' r) :
    ∀ r ∈ Icc 0 R, d.sameProductAt d' r := by
  obtain ⟨δ,hδ,hi⟩ := step 0 ⟨le_rfl,hpos⟩
    (d.initial_metric.trans d'.initial_metric.symm) (d.initial_second.trans d'.initial_second.symm)
  have hz : d.sameProductAt d' 0 := hi 0 (left_mem_Icc.mpr (le_add_of_nonneg_right hδ.1.le))
  change Icc 0 R ⊆ {r | d.sameProductAt d' r}
  apply (d.sameProductAt_closed d' hR).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hz
  intro q hq hleft
  have hq' := (J.common J').connected.out (J.common J').zero hR (Ico_subset_Icc_self hq)
  have hm := (show d.sameProductAt d' q from hleft (right_mem_Icc.mpr hq.1)).1
  obtain ⟨ε,hε,he⟩ := step q hq hm (d.second_of_prefix d' hq' (fun _ hs => hleft hs))
  exact (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hq.2).mpr
    ⟨q+ε,⟨by linarith [hε.1],by linarith [hε.2]⟩,fun r hr => he r (Ioo_subset_Icc_self hr)⟩

end Development
end Curvature
