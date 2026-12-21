import Curvature.ClassicalLapse.NormalData.Datum
import Curvature.Geometry.NormalLapse.Evolution
import Curvature.Green.LapseOrder

/-!
# Smooth fields on the original labels up to the time faces

Use one zero-shift patch for the metric, second form and lapse.
The metric extensions are used only for smoothness. The equations
are asserted on the given clock interval.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf ambient)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
open Harmonic (metricMatrix)
open Sobolev (axis)

theorem labelJointForms (hd : d.Smooth) (χ : OpenPartialHomeomorph D.M X)
    (hχ : χ ∈ maximalAtlas S ∞ D.M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => Atlas.coefficients χ (d.product.metric z.1) z.2)
      (J.carrier ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => Atlas.coefficients χ (d.product.second d.space z.1) z.2)
      (J.carrier ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => d.labelLapse z.1 (χ.symm z.2))
      (J.carrier ×ˢ χ.target) := by
  let P := (d.smooth_product hd).2.1
  have H (s : ℝ) (hs : s ∈ J.carrier) (x : D.M) (hx : x ∈ χ.source) :
      ∃ (C : NormalLapse.Patch I g J.toDomain t F χ), (s,χ x) ∈ C.W ∧
        ∀ᶠ z in 𝓝[J.carrier ×ˢ χ.target] (s,χ x),
          Atlas.coefficients χ (d.product.metric z.1) z.2 = C.h z ∧
          Atlas.coefficients χ (d.product.second d.space z.1) z.2 =
            NormalFoliation.k C.n C.B z ∧ d.labelLapse z.1 (χ.symm z.2) = C.n z := by
    obtain ⟨C,hC⟩ := P.patch hχ hs hx
    refine ⟨C,hC,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (C.block.isOpen.mem_nhds hC)] with z hz hW
    obtain ⟨r,y⟩ := z
    obtain ⟨hy,hy'⟩ := hz
    obtain ⟨p,hp,rfl⟩ := χ.surjOn hy'
    dsimp only
    rw [χ.left_inv hp]
    exact ⟨(C.spatial r hy p hp hW).symm,(C.second P hχ hy hp hW).symm,
      (C.lapse r hy p hp hW).symm⟩
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨s,y⟩ ⟨hs,hy⟩ <;>
    obtain ⟨x,hx,rfl⟩ := χ.surjOn hy <;> obtain ⟨C,hC,he⟩ := H s hs x hx
  · exact (C.block.spatial.contDiffAt (C.block.isOpen.mem_nhds hC)).contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem (he.mono fun _ h => h.1) ⟨hs,χ.map_source hx⟩
  · exact (C.block.k_smooth.contDiffAt (C.block.isOpen.mem_nhds hC)).contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem (he.mono fun _ h => h.2.1) ⟨hs,χ.map_source hx⟩
  · exact (C.block.lapse.contDiffAt (C.block.isOpen.mem_nhds hC)).contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem (he.mono fun _ h => h.2.2) ⟨hs,χ.map_source hx⟩

theorem labelJoint (hd : d.Smooth) (χ : OpenPartialHomeomorph D.M X)
    (hχ : χ ∈ maximalAtlas S ∞ D.M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => metricMatrix χ (d.product.metric z.1) z.2 i j)
      (J.carrier ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => metricMatrix χ (d.product.second d.space z.1) z.2 i j)
      (J.carrier ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => d.labelLapse z.1 (χ.symm z.2))
      (J.carrier ×ˢ χ.target) := by
  obtain ⟨hg,hk,hn⟩ := d.labelJointForms hd χ hχ
  exact ⟨(hg.clm_apply (contDiffOn_const (c := axis i))).clm_apply
    (contDiffOn_const (c := axis j)),(hk.clm_apply (contDiffOn_const (c := axis i))).clm_apply
      (contDiffOn_const (c := axis j)),hn⟩

theorem labelEvol (hd : d.Smooth) (s : J) (x : D.M) (v w : TangentSpace S x) :
    HasDerivWithinAt (fun r => d.product.metric r x v w)
      (-2 * d.labelLapse s.val x * d.product.second d.space s.val x v w) J.carrier s.val :=
  (d.smooth_product hd).2.1.metric_evolution s.property x v w

theorem labelSmooth (hd : d.Smooth) (s : J) :
    ContMDiff S 𝓘(ℝ,ℝ) ∞ (d.labelLapse s.val) :=
  (d.smooth_product hd).2.1.lapse_smooth s.property

theorem labelNormalized (s : J) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set D.M, IsCompact K ∧ ∀ x ∉ K, |1-d.labelLapse s.val x| < ε := by
  obtain ⟨K,hK,hl⟩ := d.asymptotic s ε hε
  refine ⟨d.slice s ⁻¹' K,(d.slice s).toHomeomorph.isCompact_preimage.mpr hK,fun x hx => ?_⟩
  rw [abs_sub_comm]
  exact hl (d.slice s x) hx

theorem labelRange [NoncompactSpace D.M] (hd : d.Smooth) (s : J) (x : D.M) :
    d.labelLapse s.val x ∈ Ioc 0 1 := by
  let V := Initial.normSq (d.product.riemannian d.space s) (d.product.second d.space s.val)
  have hv : ContMDiff S 𝓘(ℝ,ℝ) ∞ V :=
    (d.product.riemannian d.space s).smooth_tensor_square (d.labelledDatum s).k_regular.coarea
  have hp (y : D.M) : 0 < d.labelLapse s.val y := d.space.slab.lapse_pos _
  refine ⟨hp x,Green.lapse_order (d.product.riemannian d.space s) (d.labelSmooth hd s) hv hp
    (fun _ => sq_nonneg _) (fun y => (d.maximal_lapse s y).trans (mul_comm _ _)) ?_ x⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK,hl⟩ := d.labelNormalized s ε hε
  filter_upwards [hK.compl_mem_cocompact] with y hy
  rw [dist_comm,Real.dist_eq]
  exact hl y hy

end Curvature.Development
