import Curvature.LowReference.LeafMeasure
import Curvature.Recovery.AtomData.Sums
import Curvature.Recovery.Budgets.WordClasses

/-!
# Leaf norms of the classes `ℋ` and `𝒩`

For Lemma `st:fd179-1:domains`. The volume of each leaf of a framed product is comparable with `dx`.
A field in `ℋ` is a continuous path in `L^p(dx)` for `2 ≤ p`, hence its slice norms are bounded on
`[0,S]`, and the same holds for finite arrays with entries in `ℋ` and for all their frame words.
Every jet of positive order of an array with entries in `𝒩` is such an array. A bounded slice norm
gives a finite norm in `L²(dV)` on a cut.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold NNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open LowReference (MeasureComparable)
open SliceMeasurable (timeMeasure)

/-! ### The volume of the leaves -/

section Measure

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b Λ : ℝ}

/-- The volume of each leaf of a framed product is comparable with `dx`. -/
theorem FramedProduct.measure_comparable (P : FramedProduct C a b Λ) (s : P.J) :
    MeasureComparable (ENNReal.ofReal (Λ ^ (3/2:ℝ))) (volume : Measure X)
      (P.slab.leaves.measure s) := by
  have hc : MetricWeights.Comparable (inducedField 𝓘(ℝ,X) I (P.leaf s) g) Λ := by
    rw [(P.coordinates (P.leaf s 0)).2.2 s]
    exact fun x v => P.comparable s.val s.property x v
  have hΛ : 0 < Λ := zero_lt_one.trans_le P.one_le
  have hb := MetricWeights.matrix_bounds (C.spatial (P.slab.level s)) P.one_le hc
  have hv : P.slab.leaves.measure s = Coulomb.Window.densityMeasure
      (MetricWeights.weight (inducedField 𝓘(ℝ,X) I (P.leaf s) g)) :=
    MetricWeights.volume_eq (C.spatial (P.slab.level s))
  rw [hv]
  refine ⟨ENNReal.ofReal_ne_top,Coulomb.Window.densityMeasure_le fun x => (hb x).2.1,?_⟩
  have h := Coulomb.Window.densityMeasure_ge fun x => (hb x).1
  calc (volume : Measure X) = ENNReal.ofReal (Λ ^ (3/2:ℝ)) •
        ENNReal.ofReal (Λ ^ (-(3:ℝ)/2)) • (volume : Measure X) := by
        rw [smul_smul,← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),← Real.rpow_add hΛ,
          show (3/2:ℝ) + -(3:ℝ)/2 = 0 by ring,Real.rpow_zero,ENNReal.ofReal_one,one_smul]
    _ ≤ _ := by gcongr

end Measure

/-! ### Bulk norms of bounded slices -/

section Bulk

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ : Type*}
  [Fintype κ] {ℓ : Leaves J P M} {U : M → κ → ℝ} {c : ℝ≥0∞}

/-- A bounded slice norm over a finite interval gives a finite norm in `L²(dV)`. -/
theorem Leaves.bulk_lt_top (hc : c < ⊤) (hU : ∀ s, ℓ.slice 2 U s ≤ c) (hn : ∀ p, ℓ.lapse p ≤ 1)
    (hJ : volume J.carrier < ⊤) : ℓ.bulk U < ⊤ := by
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  have h (s : J) : ∫⁻ x, ‖arrayNorm (U (ℓ.map s x))‖ₑ ^ (2:ℝ) *
      ENNReal.ofReal (ℓ.lapse (ℓ.map s x)) ∂ℓ.measure s ≤ c ^ (2:ℝ) := by
    calc _ ≤ ∫⁻ x, ‖arrayNorm (U (ℓ.map s x))‖ₑ ^ (2:ℝ) ∂ℓ.measure s :=
          lintegral_mono fun x => mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hn _))
      _ = ℓ.slice 2 U s ^ (2:ℝ) := by
          rw [Leaves.slice,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
            ENNReal.toReal_ofNat,← ENNReal.rpow_mul]
          norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow (hU s) (by norm_num)
  calc _ ≤ ∫⁻ _ : J, c ^ (2:ℝ) ∂timeMeasure J := lintegral_mono h
    _ = c ^ (2:ℝ) * volume J.carrier := by rw [lintegral_const,Leaves.time_univ]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hc.ne) hJ

end Bulk

end Curvature.Recovery

namespace Curvature.LowReference.JetData

open Aggregation.CapInputs (hilbertModel)
open Connection.Words (composite)
open Harmonic (X)
open Recovery (SmoothArray grad jet)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₂" => hilbertModel

variable {S Λ : ℝ} {D : JetData S Λ} {f : D.times × X → ℝ} {κ : Type*}
  {U : D.times × X → κ → ℝ}

/-! ### Slices of the classes -/

/-- The slice norms in `L^p(dx)`, `2 ≤ p`, of a field in `ℋ` are bounded on `[0,S]`. -/
theorem RestrictsH.slice_bound (hf : D.RestrictsH f) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    ∃ K : ℝ≥0, ∀ t : D.times, eLpNorm (fun x : X => f (t,x)) p volume ≤ K := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨F,hF,he⟩ := hu.continuous D.length p hp
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨K.toNNReal,fun t => ?_⟩
  have h : eLpNorm (fun x : X => u (t.val,x)) p volume = ‖F t.val‖ₑ := by
    rw [Lp.enorm_def]
    exact (eLpNorm_congr_ae (he t.val t.property)).symm
  refine h.trans_le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK t.val t.property)

/-- The slices of a field in `ℋ` are square integrable for `dx`. -/
theorem RestrictsH.square (hf : D.RestrictsH f) (t : D.times) :
    MemLp (fun x : X => f (t,x)) 2 volume := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨F,-,he⟩ := hu.continuous D.length 2 le_rfl
  exact (memLp_congr_ae (he t.val t.property)).mp (Lp.memLp _)

/-- The slices of a field in `𝒩` are in `L⁶(dx)`. -/
theorem RestrictsN.six (hf : D.RestrictsN f) (t : D.times) :
    MemLp (fun x : X => f (t,x)) 6 volume := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact hu.six t.val t.property

/-! ### Arrays -/

/-- All the entries of the array are in `ℋ`. -/
def ArrayH (D : JetData S Λ) (U : D.times × X → κ → ℝ) : Prop :=
  ∀ b, D.RestrictsH fun p => U p b

/-- All the entries of the array are in `𝒩`. -/
def ArrayN (D : JetData S Λ) (U : D.times × X → κ → ℝ) : Prop :=
  ∀ b, D.RestrictsN fun p => U p b

theorem ArrayH.toN (hU : D.ArrayH U) : D.ArrayN U := fun b => (hU b).toN

theorem ArrayH.jet (hU : D.ArrayH U) (r : ℕ) : D.ArrayH (jet D.euclidean r U) :=
  fun a => (hU a.2).word _

theorem ArrayH.time (hU : D.ArrayH U) : D.ArrayH (Recovery.time D.euclidean U) :=
  fun b => (hU b).word [0]

theorem ArrayN.smooth (hU : D.ArrayN U) : SmoothArray A₂ U := fun b => (hU b).smooth

theorem ArrayN.time (hU : D.ArrayN U) : D.ArrayN (Recovery.time D.euclidean U) :=
  fun b => (hU b).time

theorem ArrayN.grad (hU : D.ArrayN U) : D.ArrayH (grad D.euclidean U) :=
  fun a => (hU a.2).gradient a.1

/-- The jets of positive order of an array with entries in `𝒩` have entries in `ℋ`. -/
theorem ArrayN.jet (hU : D.ArrayN U) (r : ℕ) : D.ArrayH (jet D.euclidean (r + 1) U) :=
  fun a => (hU a.2).word _ ⟨a.1 0,List.mem_map_of_mem (List.mem_ofFn.mpr ⟨0,rfl⟩)⟩

end Curvature.LowReference.JetData

namespace Curvature.Recovery.Budgets.ReferenceProduct

open Harmonic (X)
open LowReference.JetData

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} (D : ReferenceProduct S) {κ : Type*} [Fintype κ] {U : D.jet.times × X → κ → ℝ}

/-- The slice norms in `L²(dμ_t)` of an array with entries in `ℋ` are bounded on `[0,S]`. -/
theorem slice_bound (hU : D.jet.ArrayH U) :
    ∃ K : ℝ≥0, ∀ s, D.framed.slab.leaves.slice 2 U s ≤ K := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  choose K hK using fun b => (hU b).slice_bound 2 le_rfl
  have hc : ENNReal.ofReal ((2:ℝ) ^ (3/2:ℝ)) ^ (1/(2:ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨∑ b, (ENNReal.ofReal ((2:ℝ) ^ (3/2:ℝ)) ^ (1/(2:ℝ≥0∞)).toReal).toNNReal * K b,
    fun s => ?_⟩
  refine (Leaves.slice_split D.framed.slab.borel (fun _ => rfl)
    (fun b => (measurable_pi_apply b).comp hU.toN.smooth.measurable) one_le_two s).trans ?_
  rw [ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [slice_single,ENNReal.coe_mul,ENNReal.coe_toNNReal hc]
  refine ((D.framed.measure_comparable s).extended_norm 2 _).trans ?_
  refine mul_le_mul_right ?_ _
  refine (eLpNorm_congr_ae (.of_forall fun x => ?_)).trans_le (hK b s)
  exact congrArg (fun p => U p b) (D.framed_leaf s x)

theorem slice_lt_top (hU : D.jet.ArrayH U) (s : D.framed.J) :
    D.framed.slab.leaves.slice 2 U s < ⊤ :=
  let ⟨_,hK⟩ := D.slice_bound hU
  (hK s).trans_lt ENNReal.coe_lt_top

end Curvature.Recovery.Budgets.ReferenceProduct
