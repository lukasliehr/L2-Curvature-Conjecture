import Curvature.Optical.SignedFaces.Readers
import Curvature.Optical.SignedPhase.Areas

/-!
# Tensors on a signed optical face in a transported chart

For `st:fd149-2:chart` and `st:fd149-2:first-energies`. The components of the closed fields in the
label vectors of a transported chart are continuous up to the caps, so that they agree with the
components of the fields of the open face on the whole closed strip. In particular the
section metric satisfies `∂_t γ = 2nχ` on the closed strip.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces.FaceChart

open Angular (Space Sphere planeAt)
open FixedFace.Traces (openStrip openStrip_sub eqOn_strip strip_unique sectionMetric dtime)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open RaySup (strip)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ} {W : SignedFaces D} {σ : Sign} {θ : Sphere}
    {v K : ℝ} (C : FaceChart W σ θ v K) {z : ℝ × X}

/-- The vector field with constant components on the closed product. -/
def constant (D : UniformProduct S Λ) (x : Event) (p : D.times × Space) : TangentSpace A p :=
  Lapse.Framed.pull p x

theorem constant_smooth (x : Event) : SmoothField A (constant D x) := by
  exact SlabMetric.smooth_field (Connection.Temporal.slab_chart.mpr (Bel.ChartSmooth.const x))
    fun q => Lapse.Framed.dι_pull q x

theorem label_continuous (w : X) : ContinuousOn (fun z => C.dΦ z (0,w)) (strip S) := by
  have h : ContDiffOn ℝ ∞ (fun z => incl (C.Φ z)) (strip S) :=
    fun _ hz => (C.coords_ext hz).regular hz
  refine ((h.continuousOn_fderivWithin (strip_unique D.length) (by simp)).clm_apply
    (continuousOn_const (c := ((0,w) : ℝ × X)))).congr fun z hz => ?_
  exact DFunLike.congr_fun ((C.coords_deriv hz).fderivWithin (strip_unique D.length z hz)).symm _

theorem label_expand (z : ℝ × X) (w : X) : C.E z w = ∑ i, (finBasis ℝ Event).coord i
    (C.dΦ z (0,w)) • constant D (finBasis ℝ Event i) (C.Φ z) := by
  refine (incl_invertible (C.Φ z)).injective ?_
  change C.dΦ z (0,w) = dι (C.Φ z) _
  rw [map_sum]
  refine ((finBasis ℝ Event).sum_repr (C.dΦ z (0,w))).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  exact congrArg _ (Lapse.Framed.dι_pull (C.Φ z) _).symm

theorem coord_continuous (i : Fin (finrank ℝ Event)) (w : X) :
    ContinuousOn (fun z => (finBasis ℝ Event).coord i (C.dΦ z (0,w))) (strip S) :=
  ((finBasis ℝ Event).coord i).continuous_of_finiteDimensional.comp_continuousOn
    (C.label_continuous w)

theorem one_continuous {ℓ : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] ℝ}
    (hℓ : ∀ Y, SmoothField A Y → SmoothScalar A fun p => ℓ p (Y p)) (w : X) :
    ContinuousOn (fun z => ℓ (C.Φ z) (C.E z w)) (strip S) := by
  have h : (fun z => ℓ (C.Φ z) (C.E z w)) = fun z => ∑ i, (finBasis ℝ Event).coord i
      (C.dΦ z (0,w)) * ℓ (C.Φ z) (constant D (finBasis ℝ Event i) (C.Φ z)) := funext fun z => by
    rw [C.label_expand z w,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h]
  exact continuousOn_finsetSum _ fun i _ => (C.coord_continuous i w).mul
    ((Coarea.scalar_contMDiff (hℓ _ (constant_smooth _))).continuous.comp_continuousOn
      C.smooth.continuousOn)

theorem two_continuous
    {β : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ}
    (hβ : ∀ Y Z, SmoothField A Y → SmoothField A Z → SmoothScalar A fun p => β p (Y p) (Z p))
    (w w' : X) : ContinuousOn (fun z => β (C.Φ z) (C.E z w) (C.E z w')) (strip S) := by
  have h : (fun z => β (C.Φ z) (C.E z w) (C.E z w')) = fun z => ∑ i, (finBasis ℝ Event).coord i
      (C.dΦ z (0,w)) * β (C.Φ z) (constant D (finBasis ℝ Event i) (C.Φ z)) (C.E z w') :=
    funext fun z => by
      rw [C.label_expand z w,map_sum,sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [h]
  exact continuousOn_finsetSum _ fun i _ => (C.coord_continuous i w).mul
    (C.one_continuous (fun _ hY => hβ _ _ (constant_smooth _) hY) w')

/-- Components which agree on the open strip agree on the closed strip. -/
theorem read_one {a : ℝ × X → X →L[ℝ] ℝ} {ℓ : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ a (strip S))
    (hi : ∀ z ∈ openStrip S, ∀ w, a z w = ℓ (C.Φ z) (C.E z w))
    (hℓ : ∀ Y, SmoothField A Y → SmoothScalar A fun p => ℓ p (Y p)) (hz : z ∈ strip S) (w : X) :
    a z w = ℓ (C.Φ z) (C.E z w) :=
  eqOn_strip D.length (ha.continuousOn.clm_apply continuousOn_const) (C.one_continuous hℓ w)
    (fun z hz => hi z hz w) hz

theorem read_two {B : ℝ × X → Chart.Form X}
    {β : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ ∞ B (strip S))
    (hi : ∀ z ∈ openStrip S, ∀ w w', B z w w' = β (C.Φ z) (C.E z w) (C.E z w'))
    (hβ : ∀ Y Z, SmoothField A Y → SmoothField A Z → SmoothScalar A fun p => β p (Y p) (Z p))
    (hz : z ∈ strip S) (w w' : X) : B z w w' = β (C.Φ z) (C.E z w) (C.E z w') :=
  eqOn_strip D.length ((hB.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
    (C.two_continuous hβ w w') (fun z hz => hi z hz w w') hz

variable {K' : ℝ} (hK : K ≤ K') (h₂ : 2 ≤ K')

theorem read_chi (hz : z ∈ strip S) (w w' : X) :
    (C.traces hK h₂).read₂ (W.optical σ θ).chi z w w' =
      W.chi σ θ (C.Φ z) (C.E z w) (C.E z w') :=
  C.read_two (C.traces hK h₂).chi_smooth (fun _ hz w w' =>
    (DFunLike.congr_fun (DFunLike.congr_fun ((C.traces hK h₂).chi_inner hz) w) w').trans
      (C.pull_two hK h₂ (fun _ x y => W.inner_chi σ θ x y) hz w w'))
    (fun _ _ => W.smooth_chi σ θ) hz w w'

/-- The section metric of the chart is the one of the trace record. -/
theorem slab_metric (hz : z ∈ strip S) : C.slab.γ z = sectionMetric D.base C.x z :=
  ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun w' => (C.section_metric hz w w').symm

/-- The lapse of the trace record is the lapse of the closed product. -/
theorem read_lapse (hz : z ∈ strip S) : (C.traces hK h₂).n z =
    lapse A D.field (cutClock D.times) (C.Φ z) := by
  rw [D.lapse_eq,C.coords_eq hz]
  rfl

/-- **The metric along the generator.** `∂_t γ = 2nχ` on the closed strip. -/
theorem metric_time (hz : z ∈ strip S) (w w' : X) :
    fderivWithin ℝ C.slab.γ (strip S) z ((1,0) : ℝ × X) w w' =
      2 * (lapse A D.field (cutClock D.times) (C.Φ z) *
        W.chi σ θ (C.Φ z) (C.E z w) (C.E z w')) := by
  let H := C.traces (le_max_left K 2) (le_max_right K 2)
  have h : dtime S H.γ z w w' = 2 * (H.n z * H.read₂ (W.optical σ θ).chi z w w') :=
    H.gamma_time hz w w'
  rw [C.read_chi _ _ hz,C.read_lapse _ _ hz] at h
  rw [← h]
  have he : EqOn C.slab.γ H.γ (strip S) := fun _ h => C.slab_metric h
  rw [fderivWithin_congr he (he hz)]
  rfl

end Curvature.Optical.SignedFaces.FaceChart
