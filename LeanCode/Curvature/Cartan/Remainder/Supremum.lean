import Curvature.Cartan.Remainder.Slices
import Curvature.Cartan.Slab
import Curvature.Geometry.NormalLapse.Volume
import Curvature.Recovery.Order.SliceSup

/-!
# The supremum in time on a reference slab

For `st:a20-cartan-remainder:window`, first step. The foliation is maximal, so in the labels of the
normal product all leaves have the same volume. By the lemma of Fatou the essential supremum in time
of the slice norms of a continuous array is the ordinary supremum over all times, also at the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Connection (Level Setting)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open Recovery (Leaves)
open SliceMeasurable (timeMeasure)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)

/-- A bound for almost every time holds at every time, by the lemma of Fatou. -/
theorem time_fatou {T N : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [MeasurableSpace T] {ν : Measure T} [ν.IsOpenPosMeasure] [TopologicalSpace N]
    [MeasurableSpace N] [BorelSpace N] {μ : Measure N} {F : T × N → ℝ} (hF : Continuous F)
    (p : ℝ≥0∞) (s : T) : eLpNorm (fun x => F (s,x)) p μ ≤
      eLpNorm (fun r => eLpNorm (fun x => F (r,x)) p μ) ⊤ ν := by
  have hd : Dense {r : T | eLpNorm (fun x => F (r,x)) p μ ≤
      eLpNorm (fun r => eLpNorm (fun x => F (r,x)) p μ) ⊤ ν} := by
    refine Measure.dense_of_ae (μ := ν) ?_
    have hh := ae_le_eLpNormEssSup (f := fun r => eLpNorm (fun x => F (r,x)) p μ) (μ := ν)
    simpa only [eLpNorm_exponent_top,enorm_eq_self] using hh
  obtain ⟨r,hr,hl⟩ := mem_closure_iff_seq_limit.mp (hd s)
  have hf := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) (μ := μ) (f := fun n x => F (r n,x))
    (fun n => (hF.comp (f := fun x : N => (r n,x)) (by fun_prop)).aestronglyMeasurable)
    (fun x => F (s,x))
    (.of_forall fun x => (hF.tendsto (s,x)).comp (hl.prodMk_nhds tendsto_const_nhds))
  exact hf.trans ((liminf_le_liminf (.of_forall hr)).trans_eq (liminf_const _))

/-- Lebesgue measure on a time domain charges every nonempty open set. -/
theorem domain_open (J : Time.Domain) : (timeMeasure J.toInterval).IsOpenPosMeasure := by
  obtain ⟨u,hu,v,hv,huv⟩ := J.proper
  haveI : Nontrivial J.toInterval := ⟨⟨u,hu⟩,⟨v,hv⟩,fun he => huv.ne (congrArg Subtype.val he)⟩
  exact SliceMeasurable.time_open_pos J.toInterval

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {J : Time.Domain} {a : J} {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold S ∞ (Leaf J t s)] {Φ : ℝ × Leaf J t a → M}
  (h : ReferenceSlab C J a b Φ) {κ : Type*} [Fintype κ] {U : M → κ → ℝ}

attribute [local instance] leafCountable

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include h in
/-- The leaves in the labels of the normal product. -/
theorem label_level (s : J) : Level I S t s.val (NormalLapse.leaf Φ s.val) :=
  have hs := h.product.slab
  ⟨chartExtensions_of_smooth contMDiff_id,hs.embedding s,hs.smooth s,
    chartExtensions_of_smooth (hs.smooth s),hs.immersion s,hs.levels s⟩

/-- The slice norms are norms for one measure on the labels. -/
theorem slice_labels [Nonempty M] (U : M → κ → ℝ) (p : ℝ≥0∞) (s : J) :
    h.framed.leaves.slice p U s = eLpNorm (fun x => arrayNorm (U (Φ (s.val,x)))) p
      (volumeMeasure (C.spatial (label_level h a))) := by
  refine (Recovery.level_norm C (h.level s) (label_level h s) (fun q => arrayNorm (U q)) p).trans ?_
  exact congrArg (fun μ : Measure (Leaf J t a) =>
    eLpNorm (fun x => arrayNorm (U (Φ (s.val,x)))) p μ)
      (h.product.volume_eq (EuclideanSpace.basisFun (Fin 3) ℝ) h.product_maximal s a)

/-- **The essential supremum in time is the supremum over all times.** -/
theorem ordinary_sup [Nonempty M] (hU : Continuous U) (p : ℝ≥0∞) :
    h.framed.leaves.mixed ⊤ p U = h.framed.leaves.sup p U := by
  have hn : Continuous fun q : J × Leaf J t a => arrayNorm (U (Φ (q.1.val,q.2))) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hU.comp h.product.embedding.continuous)).pow 2)
  haveI : (timeMeasure J.toInterval).IsOpenPosMeasure := domain_open J
  have he : h.framed.leaves.slice p U = fun s : J => eLpNorm (fun x : Leaf J t a =>
      arrayNorm (U (Φ (s.val,x)))) p (volumeMeasure (C.spatial (label_level h a))) :=
    funext (slice_labels h U p)
  refine le_antisymm (h.framed.leaves.mixed_le_sup h.framed.length ⊤ p U) ?_
  rw [Leaves.sup,Leaves.mixed,he]
  exact iSup_le fun s => time_fatou hn p s

end Curvature.Cartan.Remainder
