import Curvature.Introduction.Development.Setting
import Curvature.Geometry.MaximalSlab
import Curvature.Sequence.DistanceCutoffs

/-!
# Closed time strips and compact exhaustions

For `st:fd208-1:slabs-cutoffs`, use the temporal structure on the
literal time cut. The Cauchy test subtracts the left endpoint from
the physical clock and the target. Normal lines are those of the
restricted product and include both within-time velocities.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Bundle
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

def Time.Domain.closedInterval {a b : ℝ} (hab : a < b) : Time.Domain where
  carrier := Icc a b
  connected := ordConnected_Icc
  proper := ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab⟩

namespace IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField 𝓘(ℝ,E) M} (hg : IsRiemannian 𝓘(ℝ,E) g)

local notation "I₀" => 𝓘(ℝ,E)

/-- The differential is measured in the induced Riemannian operator
norm. The same proof allows an empty manifold. -/
theorem cutoff_sequence_of_complete (hc : hg.LengthComplete) :
    ∃ c : hg.CutoffSequence, ∀ n, c.ε n ≤ 3 / (n+1:ℝ) := by
  obtain ⟨χ,hχ,hl⟩ := Sequence.integer_cutoffs hg hc
  have he (n : ℕ) : (⨆ p, hg.differentialNorm (χ n) p) ≤ 3 / (n+1:ℝ) := by
    rcases isEmpty_or_nonempty M with h | h
    · rw [Real.iSup_of_isEmpty]
      positivity
    apply ciSup_le
    intro p
    letI : RiemannianBundle (fun x : M => TangentSpace I₀ x) := hg.tangentMetric
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [norm_tangentSpace_vectorSpace,Real.norm_eq_abs,hg.tangent_norm]
    exact (hχ n).2.2.2.1 p v
  have ht : Tendsto (fun n : ℕ => 3 / (n+1:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  have hz : Tendsto (fun n => ⨆ p, hg.differentialNorm (χ n) p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => Real.iSup_nonneg (hg.differentialNorm_nonneg _)) he
  exact ⟨⟨χ,fun n => (hχ n).1.of_le (by simp),fun n => (hχ n).2.1,
    fun n => (hχ n).2.2.1,hl,hz⟩,he⟩

end IsRiemannian

namespace Development

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem leaf_cutoffs (s : J) : Nonempty (d.space.slab.slice_metric s).CutoffSequence := by
  letI : SecondCountableTopology (Leaf J.toDomain t s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact ⟨(IsRiemannian.cutoff_sequence_of_complete _ (d.complete s)).choose⟩

variable (hd : d.Smooth) {a b : ℝ} (hab : a < b) (hK : Icc a b ⊆ J.carrier)

include hd

theorem maximal_slab :
    let K := Time.Domain.closedInterval hab
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    MaximalSlab (C.metric g) K (restricted t K) a b (C.temporalSpace d.space hK).slab.orientation := by
  let K := Time.Domain.closedInterval hab
  let C := TimeCut.restrict d.space (K := K) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  let B := C.temporalSpace d.space hK
  let P := C.parametrization d.space d.product hK
  refine ⟨rfl,C.atlas,B.slab.metric,?_,C.smooth_clock hd,B.onto,B.slab.timelike,
    B.slab.negative_gradient_future,?_,?_,?_⟩
  · have hv := C.vacuum d.space.slab.metric
      ((d.space.slab.metric.toSmoothMetric.vacuumOn_univ).mpr d.vacuum)
    exact fun p => hv p (mem_univ _)
  · intro s
    exact ⟨B.slab.smooth s,B.slab.slice_metric s,C.leaf_complete d.space hK s (d.complete _),
      C.leaf_maximal d.space d.product hK s (d.maximal _),C.leaf_lapse d.space hK s (d.asymptotic _)⟩
  · intro s U γ hγ
    simpa only [sub_left_inj] using C.cauchy d.space d.product hK d.cauchy s.property U γ hγ
  · intro p
    obtain ⟨γ,hp,_,hc,hv⟩ := P.normal_line p
    exact ⟨γ,hp,hc,hv⟩

/-- Flow on the slab preserves the label from the full development. -/
theorem slab_flow :
    let K := Time.Domain.closedInterval hab
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    let B := d.maximal_slab hd hab hK
    ∀ s r : K, ∀ p : Leaf K (restricted t K) s,
      (B.flow s r p).val.val = F (r.val,d.product.label p.val.val) := by
  intro K C B s r p
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  let P := C.parametrization d.space d.product hK
  let x := d.product.label p.val.val
  have hx : P.label p.val = x := congrArg Prod.snd (C.inverse_product d.space d.product hK p.val)
  have he : d.product.restrict (K := K) hK (s.val,x) = p.val := by
    rw [← hx]
    exact congrArg Subtype.val (P.map_label s p)
  exact (congrArg Subtype.val (B.flow_unique
    (γ := fun u => d.product.restrict (K := K) hK (u,x)) s p he (P.path_regular x)
    (fun _ hu => P.path_velocity hu x) r)).trans (d.product.restrict_val (K := K) hK r.property x)

end Development
end Curvature
