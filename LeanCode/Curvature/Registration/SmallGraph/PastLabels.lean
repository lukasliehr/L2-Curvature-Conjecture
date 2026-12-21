import Curvature.Registration.SmallGraph.Comparison
import Curvature.Registration.SmallGraph.PastNormal

/-!
# The prescribed labels on the past model face

For `st:fe001-1:graphs` take the same source patch on both sides
of the comparison. The map into the one-sided model parametrizes
a relatively open part of its boundary, including the whole core.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Scalar (Target)
open Sobolev (axis)
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Past

variable {V : Opens Target} {R : Reference V}

open Metric
open Temporal (Leaf)
open Einstein (point spacePart)

variable {M : Type*} [TopologicalSpace M] {t : M → ℝ} {J : Time.Domain} {c : J}
    {e : OpenPartialHomeomorph (Leaf J t c) X} {a : ℝ}
    (ha : 0 < a) (hv : R.V = cylinder a 6) (he : e.target = ball 0 5)
    (hy : ⇑R.y = Subtype.val) (hu : R.y.source = univ)

include ha hv he hy

theorem label_value (q : patch e) :
    (R.zeroLevel (e q.val)).val = point 0 (e q.val) := by
  have hh := R.zeroLevel_chart (maps_zero ha hv he q.property)
  rw [hy] at hh
  exact hh

def label (q : patch e) : region V :=
  ⟨⟨-(R.zeroLevel (e q.val)).val,by
    rw [label_value ha hv he hy]
    simp⟩,by
    change - -(R.zeroLevel (e q.val)).val ∈ V
    rw [neg_neg]
    exact (R.zeroLevel _).property⟩

theorem into_label (q : patch e) : into (label ha hv he hy q) = R.zeroLevel (e q.val) :=
  Subtype.ext (neg_neg _)

theorem label_boundary (q : patch e) : (I).IsBoundaryPoint (label ha hv he hy q) := by
  apply (MaximalSlab.face_coordinate (mem_extChartAt_source _)).mpr
  change (-(R.zeroLevel (e q.val)).val) 0 = 0
  rw [label_value ha hv he hy]
  simp

theorem label_relative : IsOpen ((Subtype.val : (I).boundary (region V) → region V) ⁻¹'
    range (label ha hv he hy)) := by
  let f := fun q : (I).boundary (region V) => spacePart (into q.val).val
  have hc : Continuous f := Einstein.spacetime.symm.continuous.snd.comp
    (continuous_subtype_val.comp (into_continuous.comp continuous_subtype_val))
  have hh : (Subtype.val : (I).boundary (region V) → region V) ⁻¹' range (label ha hv he hy) =
      f ⁻¹' ball 0 5 := by
    ext q
    constructor
    · rintro ⟨p,hp⟩
      change spacePart (into q.val).val ∈ ball 0 5
      rw [← hp,into_label,label_value ha hv he hy,Einstein.spacePart_point,← he]
      exact e.map_source p.property
    · intro hx
      have hm : f q ∈ e.target := by rw [he]; exact hx
      let p : patch e := ⟨e.symm (f q),e.map_target hm⟩
      refine ⟨p,?_⟩
      have hz : q.val.val.val 0 = 0 :=
        (MaximalSlab.face_coordinate (mem_extChartAt_source q.val)).mp q.property
      have hz' : (into q.val).val 0 = 0 := by
        change (-q.val.val.val) 0 = 0
        simp [hz]
      have hp : e p.val = f q := e.right_inv hm
      apply Subtype.ext
      apply Subtype.ext
      change -(R.zeroLevel (e p.val)).val = q.val.val.val
      rw [label_value ha hv he hy,hp]
      change -point 0 (spacePart (into q.val).val) = q.val.val.val
      have hx' := Einstein.point_spacePart (into q.val).val
      rw [hz'] at hx'
      rw [hx']
      exact neg_neg _
  rw [hh]
  exact isOpen_ball.preimage hc

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (hc : e ∈ maximalAtlas S ∞ (Leaf J t c))

include hc

omit hy in
theorem zero_smooth : ContMDiffOn S D₄ ∞ (R.zeroLevel ∘ e) e.source :=
  R.zeroLevel_smooth.comp ((IsManifold.mem_maximalAtlas_iff_contMDiffOn e).mp hc).1
    (maps_zero ha hv he)

theorem label_smooth : ContMDiff S I ∞ (label ha hv he hy) := by
  have hf : ContMDiff S D₄ ∞ ((R.zeroLevel ∘ e) ∘ (Subtype.val : patch e → Leaf J t c)) :=
    (zero_smooth ha hv he hc).comp_contMDiff contMDiff_subtype_val (fun q => q.property)
  have hg := (contMDiff_subtype_val (U := V) («I» := D₄) (n := ∞)).comp hf
  intro q
  exact contMDiffAt_iff_target.mpr
    ⟨(continuous_induced_rng.mpr (continuous_induced_rng.mpr hg.continuous.neg) :
      Continuous (label ha hv he hy)).continuousAt,(hg q).neg⟩

theorem label_embedding : Topology.IsEmbedding (label ha hv he hy) := by
  apply Topology.IsEmbedding.of_comp (label_smooth ha hv he hy hc).continuous into_continuous
  rw [show into ∘ label ha hv he hy = e.source.restrict (R.zeroLevel ∘ e)
    from funext (into_label ha hv he hy)]
  exact terminal_embedding (maps_zero ha hv he)

theorem label_deriv (q : patch e) :
    mfderiv S D₄ (into ∘ label ha hv he hy) q = mfderiv S D₄ (R.zeroLevel ∘ e) q.val := by
  have hf := ((zero_smooth ha hv he hc).contMDiffAt
    (e.open_source.mem_nhds q.property)).mdifferentiableAt (by simp)
  have hh := mfderiv_comp q hf
    ((contMDiff_subtype_val («I» := S) (U := patch e) (n := ∞) q).mdifferentiableAt (by simp))
  rw [Harmonic.inclusion_derivative] at hh
  rw [show into ∘ label ha hv he hy =
    (R.zeroLevel ∘ e) ∘ (Subtype.val : patch e → Leaf J t c) from funext (into_label ha hv he hy)]
  exact hh

theorem induced_label (k : BilinearField D₄ V) (q : patch e) :
    inducedField S D₄ (into ∘ label ha hv he hy) k q =
      inducedField S D₄ (R.zeroLevel ∘ e) k q.val := by
  ext u v
  rw [inducedField_apply,label_deriv ha hv he hy hc,Function.comp_apply,
    into_label]
  rfl

end Past
end Curvature.Registration.SmallGraph
