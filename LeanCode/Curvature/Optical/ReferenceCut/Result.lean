import Curvature.Geometry.EuclideanComparison
import Curvature.Geometry.ComparableCoordinates
import Curvature.Geometry.IsometricPullbacks.Distance
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Optical.ReferenceCut.Items
import Curvature.Optical.ReferenceCut.Second

/-!
# Reference data on a closed product cut

Lemma `st:fd119-1:reference-cut`. The levels of the clock over `[r,s]` are copies of ℝ³ with
the metrics g(t), which are complete by comparison with the Euclidean metric. The remaining
items restrict from the normal product or come from its label identification.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock)
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S" => 𝓘(ℝ,Space)

namespace ReferenceCut

section Leaves

variable {K : Time.Domain} (s : K)

/-- The spatial coordinate of a level of the clock. -/
def leafHomeo : Leaf K (cutClock K) s ≃ₜ Space where
  toFun q := q.val.2
  invFun x := ⟨(s,x),rfl⟩
  left_inv q := Subtype.ext (Prod.ext (Subtype.ext q.property.symm) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- The global chart of a level given by its spatial coordinate. -/
@[implicit_reducible] def leafCharts (K : Time.Domain) (s : K) :
    ChartedSpace Space (Leaf K (cutClock K) s) :=
  (leafHomeo s).toOpenPartialHomeomorph.singletonChartedSpace rfl

attribute [local instance] leafCharts

theorem leafManifold (K : Time.Domain) (s : K) : IsManifold S ∞ (Leaf K (cutClock K) s) :=
  (leafHomeo s).toOpenPartialHomeomorph.isManifold_singleton rfl

attribute [local instance] leafManifold

/-- The spatial coordinate as a diffeomorphism. -/
def leafDiffeo : Leaf K (cutClock K) s ≃ₘ^∞⟮S,S⟯ Space where
  toEquiv := (leafHomeo s).toEquiv
  contMDiff_toFun := by
    intro q
    exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := S) (n := ∞) q)
      (mem_chart_source Space q)
  contMDiff_invFun := by
    intro x
    have h := contMDiffOn_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := S) (n := ∞) ((leafHomeo s).symm x))
    exact h.contMDiffAt univ_mem

theorem inclusion_eq (a : K) :
    inclusion K (cutClock K) s = NormalLapse.leaf (label (leafDiffeo s) a) s.val :=
  funext fun q => (label_mem (leafDiffeo s) a s.property q).trans
    (Prod.ext (Subtype.ext q.property.symm) rfl) |>.symm

end Leaves

end ReferenceCut

namespace NormalizedPhase.Product

open ReferenceCut

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

attribute [local instance] leafCharts leafManifold

/-- The time orientation of the cut in which `∂_t` is future directed. -/
def cutOrientation {K : Time.Domain} (hK : K.carrier ⊆ I) :
    DivCurl.TimeOrientation A (P.cutField hK) :=
  (P.cut_product hK (Diffeomorph.refl S Space ∞)
    ⟨K.proper.choose,K.proper.choose_spec.1⟩).slab.orientation

theorem cutOrientation_future {K : Time.Domain} (hK : K.carrier ⊆ I) (q : K × Space)
    (v : TangentSpace A q) : (P.cutOrientation hK).future q v ↔
      P.metric (incl q) (dι q v) (dι q v) < 0 ∧ 0 < (dι q v).1 := by
  have h := (P.cut_product hK (Diffeomorph.refl S Space ∞)
    ⟨K.proper.choose,K.proper.choose_spec.1⟩).slab.future_iff_dt_pos q v
  refine h.trans (and_congr ?_ ?_)
  · rw [← P.cutField_apply hK]
    rfl
  · have hd : mvfderiv A (cutClock K) q v = (dι q v).1 := by
      have hc := (has_deriv (J := K) (F := Prod.fst) (q := q) (W := ℝ)
        differentiableWithinAt_fst).mfderiv
      rw [fderivWithin_fst (Slab.unique K.connected ⟨_,K.proper.choose_spec.1,_,
        K.proper.choose_spec.2.choose_spec.1,K.proper.choose_spec.2.choose_spec.2.ne⟩ _
          (incl_mem q))] at hc
      exact DFunLike.congr_fun hc v
    rw [hd]

/-- The slices are complete by comparison with the Euclidean metric. -/
theorem slice_complete {t M : ℝ} (ht : t ∈ I) (hM : m ≤ M)
    (hg : ∀ x v, NormalData.bilinear (P.g (t,x)) v v ≤ M * ‖v‖^2) :
    (P.slice_riemannian ht).LengthComplete :=
  (P.slice_riemannian ht).lengthComplete_iff.mpr
    ((P.slice_riemannian ht).metric_comparison P.lower hM fun x v =>
      ⟨P.h_lower (p := (t,x)) ⟨ht,mem_univ _⟩ v,(P.h_form (t,x) v v).trans_le (hg x v)⟩).2.1

/-- The levels of the cut are complete embedded copies of the slices. -/
theorem cut_level {K : Time.Domain} (hK : K.carrier ⊆ I) (s : K) :
    Connection.Level A S (cutClock K) s.val (inclusion K (cutClock K) s) ∧
    ∀ hg : IsRiemannian S (inducedField S A (inclusion K (cutClock K) s) (P.cutField hK)),
      (P.slice_riemannian (hK s.property)).LengthComplete → hg.LengthComplete := by
  have he := inclusion_eq s s
  let Q := P.cut_product hK (leafDiffeo s) s
  have hi : IsRiemannian S (inducedField S A (inclusion K (cutClock K) s) (P.cutField hK)) := by
    rw [he]
    exact Q.slice_metric s.property
  refine ⟨Cartan.ReferenceSlab.level_of_embedding s (he ▸ Q.leaf_smooth s.property) hi,
    fun hg hc => ?_⟩
  refine (IsometricPullback.complete_iff (leafDiffeo s) hg (P.slice_riemannian (hK s.property))
    ?_).mpr hc
  rw [he]
  exact (P.cut_slice hK (leafDiffeo s) s s.property).symm

/-- Lemma `st:fd119-1:reference-cut`. The identification sends `(t,(r,x))` to `(t,x)`. -/
theorem reference_cut {r s M : ℝ} (hrs : r < s) (hJ : Icc r s ⊆ I) (hM : m ≤ M)
    (hg : ∀ t ∈ Icc r s, ∀ x v, NormalData.bilinear (P.g (t,x)) v v ≤ M * ‖v‖^2)
    (hn : ∀ t ∈ Icc r s, ∀ x, P.n (t,x) ≤ 1)
    (hR : P.lorentzian.toSmoothMetric.VacuumOn {q | P.clock q ∈ Icc r s})
    (hk : ∀ t (ht : t ∈ Icc r s), ∀ x : Space, Initial.trace (P.slice_riemannian (hJ ht))
      (fun x : Space => P.k (t,x) : BilinearField S Space) x = 0) :
    let K := Time.Domain.closedInterval hrs
    let a : K := ⟨r,left_mem_Icc.mpr hrs.le⟩
    Items (P.cutField (K := K) hJ) (P.cutOrientation (K := K) hJ) K (cutClock K) a s
        (label (leafDiffeo a) a) ∧
      ∀ t (ht : t ∈ Icc r s) x, label (leafDiffeo a) a (t,⟨(a,x),rfl⟩) = (⟨t,ht⟩,x) := by
  intro K a
  refine ⟨⟨rfl,?_,P.cut_product (K := K) hJ (leafDiffeo a) a,fun p => ?_,
    P.cut_vacuum (K := K) hJ hR,
    fun t => (P.cut_level (K := K) hJ t).1,fun t => (P.cut_level (K := K) hJ t).2 _
      (P.slice_complete (hJ t.property) hM (hg t.val t.property)),
    fun p => (P.cut_lapse (K := K) hJ p).trans_le (hn _ p.1.property _),
    fun t x => (P.cut_trace (K := K) hJ (leafDiffeo a) a t.property x).trans (hk _ t.property _)⟩,
    fun t ht x => label_mem (leafDiffeo a) a (K := K) ht _⟩
  · have hc : I ⊆ Icc 0 τ := by
      obtain h | h := P.interval <;> rw [h]
      exact Ico_subset_Icc_self
    have hr := hc (hJ (left_mem_Icc.mpr hrs.le))
    have hs := hc (hJ (right_mem_Icc.mpr hrs.le))
    change s - r ≤ 1
    linarith [hr.1,hs.2,P.time.2]
  · exact Coarea.TemporalSlab.negative_gradient_future _ p

end NormalizedPhase.Product

end Curvature.Optical
