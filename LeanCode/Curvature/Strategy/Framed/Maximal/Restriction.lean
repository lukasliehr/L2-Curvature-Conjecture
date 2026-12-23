import Curvature.Atoms.Setting.Slab
import Curvature.Connection.Classes.TemporalBound
import Curvature.Geometry.MaximalSlab.NormalProduct
import Curvature.Geometry.TimeCut
import Curvature.ProductSlab.PullbackFrame
import Curvature.Strategy.Framed.Maximal.Leaves
import Curvature.Strategy.Slab

/-!
# Maximal slabs in a uniform normal product

Lemma `st:fd149-2:slab`. For `0 ≤ r < s ≤ S` the part `[r,s] × ℝ³` of a uniform normal product is
a framed maximal slab in the sense of `st:bobo6:setting`(F) and a temporal slab, with the normal
product `(τ,(r,x)) ↦ (τ,x)`. The squared lengths of the connection matrices of the product and of
their spatial frame derivatives are twice the sums over the pairs `α < β` of the lowered entries.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

section Etale

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K : Time.Domain}

/-- The inclusion of a cut has local extensions and an invertible differential, also at the new
caps. -/
theorem TimeCut.Structure.etale (C : TimeCut.Structure I t K) (hd : finrank ℝ E = 4) :
    letI := C.charts
    ProductSlab.Etale (𝓡∂ 4) I (Subtype.val : TimeCut.Cut t K → M) := by
  letI := C.charts
  exact ⟨(finrank_euclideanSpace_fin).trans hd.symm,C.smooth,C.extensions,C.invertible⟩

end Etale

namespace Optical.Lapse.UniformProduct

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open ReferenceCut
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] leafCharts leafManifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

variable {S Λ : ℝ} (D : UniformProduct S Λ) {r s : ℝ} (hrs : r < s) (hK : Icc r s ⊆ Icc 0 S)

/-- The charts of `[r,s] × ℝ³` with its two caps. -/
def cutting : TimeCut.Structure A (cutClock D.times) (Time.Domain.closedInterval hrs) :=
  TimeCut.restrict D.space hK

theorem maximal_slab :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    MaximalSlab (C.metric D.field) K (restricted (cutClock D.times) K) r s
      (C.temporalSpace D.space hK).slab.orientation := by
  let K := Time.Domain.closedInterval hrs
  let C := D.cutting hrs hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let B := C.temporalSpace D.space hK
  let P := D.slabMetric.parametrization ⟨r,hK ⟨le_rfl,hrs.le⟩⟩
  let Q := C.parametrization D.space P hK
  refine ⟨rfl,C.atlas,B.slab.metric,?_,C.smooth_clock cut_clock,B.onto,B.slab.timelike,
    B.slab.negative_gradient_future,?_,?_,?_⟩
  · have hv := C.vacuum D.space.slab.metric
      ((D.space.slab.metric.toSmoothMetric.vacuumOn_univ).mpr D.setting_vacuum)
    exact fun p => hv p (mem_univ _)
  · intro u
    exact ⟨B.slab.smooth u,B.slab.slice_metric u,C.leaf_complete D.space hK u (D.leaf_complete _),
      C.leaf_maximal D.space P hK u (D.leaf_maximal _),
      C.leaf_lapse D.space hK u fun _ hε => D.leaf_lapse _ hε⟩
  · intro u U γ hγ
    simpa only [sub_left_inj] using
      C.cauchy D.space P hK (fun v hv => D.cauchy ⟨v,hv⟩) u.property U γ hγ
  · intro p
    obtain ⟨γ,hp,_,hc,hv⟩ := Q.normal_line p
    exact ⟨γ,hp,hc,hv⟩

/-- The adapted frame on `[r,s] × ℝ³`. The inclusion maps it to the given frame. -/
def cutFrame (p : Cut (cutClock D.times) (Time.Domain.closedInterval hrs)) :
    letI := (D.cutting hrs hK).charts
    Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p) :=
  letI := (D.cutting hrs hK).charts
  (D.fieldFrame p.val).map ((D.cutting hrs hK).invertible p).choose.symm.toLinearEquiv

theorem cutFrame_map (p : Cut (cutClock D.times) (Time.Domain.closedInterval hrs)) (i : Fin 4) :
    letI := (D.cutting hrs hK).charts
    mfderiv (𝓡∂ 4) A Subtype.val p (D.cutFrame hrs hK p i) = D.fieldFrame p.val i := by
  letI := (D.cutting hrs hK).charts
  rw [← ((D.cutting hrs hK).invertible p).choose_spec]
  exact ((D.cutting hrs hK).invertible p).choose.apply_symm_apply _

/-- **Lemma** `st:fd149-2:slab`. The restriction to `[r,s]` is a framed maximal slab. -/
def framed_slab :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    Atoms.FramedSlab (C.metric D.field) K (restricted (cutClock D.times) K) r s
      (C.temporalSpace D.space hK).slab.orientation :=
  let K := Time.Domain.closedInterval hrs
  let C := D.cutting hrs hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  { slab := D.maximal_slab hrs hK
    duration := by
      have hr := (hK ⟨le_rfl,hrs.le⟩).1
      have hs := (hK ⟨hrs.le,le_rfl⟩).2
      linarith [D.time]
    frame := D.cutFrame hrs hK
    orthonormal := fun p i k => by
      rw [ContinuousLinearMap.toBilinForm_apply,C.metric_apply,D.cutFrame_map hrs hK,
        D.cutFrame_map hrs hK]
      exact D.setting.orthonormal p.val i k
    first := fun p => by
      apply (C.invertible p).injective
      rw [D.cutFrame_map hrs hK]
      exact (D.setting.first p.val).trans (C.normal D.space.slab.metric D.space.slab.clock p).symm
    smooth := fun i => (C.etale D.space.slab.dimension).field (D.setting.smooth i)
      fun p => D.cutFrame_map hrs hK p i
    lapse_bounds := fun p => by
      rw [C.lapse D.space.slab.metric D.space.slab.clock p,D.lapse_eq]
      have h := D.lapse _ (incl_mem p.val)
      exact ⟨h.1,h.2.trans (by norm_num)⟩ }

/-- The normal flow of the restriction is `(a,x) ↦ (b,x)`. -/
theorem flow_apply :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let B := D.maximal_slab hrs hK
    ∀ a b : K, ∀ p : Leaf K (restricted (cutClock D.times) K) a,
      (B.flow a b p).val.val = (⟨b.val,hK b.property⟩,p.val.val.2) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro B a b p
  let c : D.times := ⟨r,hK ⟨le_rfl,hrs.le⟩⟩
  let P := D.slabMetric.parametrization c
  let Q := C.parametrization D.space P hK
  have hv (u : ℝ) (hu : u ∈ K.carrier) (x : Space) :
      (P.restrict (K := K) hK (u,x)).val = (⟨u,hK hu⟩,x) :=
    (P.restrict_val (K := K) hK hu x).trans (SlabMetric.points_mem c (hK hu) x)
  have he : P.restrict (K := K) hK (a.val,p.val.val.2) = p.val :=
    Subtype.ext ((hv _ a.property _).trans (Prod.ext (Subtype.ext p.property.symm) rfl))
  exact (congrArg Subtype.val (B.flow_unique
    (γ := fun u => P.restrict (K := K) hK (u,p.val.val.2)) a p he (Q.path_regular _)
    (fun _ hu => Q.path_velocity hu _) b)).trans (hv _ b.property _)

/-- **Lemma** `st:fd149-2:slab`. The restriction is a temporal slab, and `(τ,(r,x)) ↦ (τ,x)` is its
normal product over the lower cap. -/
theorem temporal_product :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let B := (D.framed_slab hrs hK).slab
    let c : K := ⟨r,le_rfl,hrs.le⟩
    Coarea.TemporalSlab (V := Harmonic.X) (𝓡∂ 4) (C.metric D.field) K
      (restricted (cutClock D.times) K) (Leaf K (restricted (cutClock D.times) K))
      (inclusion K (restricted (cutClock D.times) K)) ∧
    NormalLapse.Product (V := Harmonic.X) (𝓡∂ 4) (C.metric D.field) K
      (restricted (cutClock D.times) K) (B.product c) ∧
    ∀ τ : K, ∀ p : Leaf K (restricted (cutClock D.times) K) c,
      (B.product c (τ,p)).val = (⟨τ.val,hK τ.property⟩,p.val.val.2) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro B c
  exact ⟨B.slab,B.normal_record c,fun τ p => (congrArg Subtype.val (B.product_flow c τ p)).trans
    (D.flow_apply hrs hK c τ p)⟩

/-- The part `[0,s] × ℝ³` as a slab of the main construction. -/
def initialSlab (hs : 0 < s) (hS : s ≤ S) : Strategy.Slab.{0} :=
  let hK : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hS
  let K := Time.Domain.closedInterval hs
  let C := D.cutting hs hK
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  let B := D.framed_slab hs hK
  { M := Cut (cutClock D.times) K
    g := C.metric D.field
    t := restricted (cutClock D.times) K
    o := (C.temporalSpace D.space hK).slab.orientation
    τ := s
    positive := hs
    maximal := B.slab
    frame := B.frame
    orthonormal := B.orthonormal
    first := B.first
    smooth := B.smooth }

/-- The squared lengths of the connection matrices `A_μ` of the product and of their frame
derivatives are twice the sums over the pairs `α < β` in the conventions of (F). -/
theorem connection_squares :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let F := (D.framed_slab hrs hK).setting
    ∀ (p : Cut (cutClock D.times) K) (μ ν : Fin 4),
      ∑ α, ∑ β, (D.A μ (incl p.val) α β)^2 =
        2 * Connection.upperSquares (Atoms.connection F μ p) ∧
      ∑ α, ∑ β, (fderivWithin ℝ (fun z => D.A μ z α β) (slab S) (incl p.val)
          (D.e ν (incl p.val)))^2 = 2 * Atoms.connectionDerivativeSq F p ν μ := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro F p μ ν
  let h := C.etale D.space.slab.dimension
  have hC (q : Cut (cutClock D.times) K) (i : Fin 4) :
      mfderiv (𝓡∂ 4) A Subtype.val q (F.e i q) = D.setting.e i q.val := D.cutFrame_map hrs hK q i
  have ha (q : Cut (cutClock D.times) K) : F.A μ q = D.A μ (incl q.val) :=
    (h.A_map D.setting F hC q μ).trans (Framed.setting_A μ q.val)
  have h₀ := F.entry_norm [] (F.e μ) p
  have h₁ := F.entry_norm [F.e ν] (F.e μ) p
  refine ⟨Eq.trans ?_ (h₀.1.trans h₀.2),Eq.trans ?_ (h₁.1.trans h₁.2)⟩
  · rw [← ha]
    rfl
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => congrArg (· ^ 2) ?_
    have hs := (D.setting.smooth_A μ α β).mdifferentiable
    have he : (fun q => D.setting.A μ q α β) = (fun z => D.A μ z α β) ∘ incl :=
      funext fun q => congrFun (congrFun (Framed.setting_A μ q) α) β
    have hb : Connection.D A (D.setting.e ν) (fun q => D.setting.A μ q α β) p.val =
        fderivWithin ℝ (fun z => D.A μ z α β) (slab S) (incl p.val) (D.e ν (incl p.val)) := by
      rw [he]
      exact Framed.setting_D (hm := D.maximal) (D.A_smooth μ α β) ν p.val
    exact hb.symm.trans ((h.D_map D.setting F hC p hs ν).symm.trans
      (congrArg (fun f => Connection.D (𝓡∂ 4) (F.e ν) f p) (funext fun q =>
        (congrFun (congrFun (h.A_map D.setting F hC q μ) α) β).symm)))

end Optical.Lapse.UniformProduct
end Curvature
