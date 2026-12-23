import Curvature.Aggregation.PhaseTransport.Kernel
import Curvature.Aggregation.PhaseTransport.Flat
import Curvature.Optical.PhaseSlab.Projected
import Curvature.Optical.AngularGeometry.SlabRules

/-!
# Regularity and covariant derivative of tensor integrals

Second part of Lemma `st:aggregation:phase`. A jointly smooth real kernel gives a tensor integral
whose chart components are continuous on the closed slab and differentiable at interior times. Its
covariant derivative is the integral of the covariant derivative of the kernel plus the integral
with the derivative of the phase and the datum `|ξ|h`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Spectral
open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Optical.Slab (side coord)
open Chart (Lin slotAction slotAction_apply)
open Function (update)

section Charts

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : OpenPartialHomeomorph M E} {f : ℝ × E → Sphere → F} {z : ℝ × E}

variable (J χ) in
/-- A family over a product chart that is smooth in every chart of the angles. -/
def ChartSmooth (f : ℝ × E → Sphere → F) : Prop :=
  ∀ ψ ∈ maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere,
    (patch J χ ψ.open_target).Smooth fun q => f q.1 (ψ.symm q.2)

omit [NormedSpace ℝ E] in
theorem region_interior (hz : z.1 ∈ interior J.carrier) (hx : z.2 ∈ χ.target) :
    region J χ ∈ 𝓝 z := by
  have h1 : interior J.carrier ×ˢ χ.target ∈ 𝓝 z :=
    (isOpen_interior.prod χ.open_target).mem_nhds ⟨hz,hx⟩
  filter_upwards [h1] with w hw
  exact ⟨⟨interior_subset hw.1,mem_univ _⟩,⟨mem_univ _,hw.2⟩⟩

namespace ChartSmooth

variable (hf : ChartSmooth J χ f)
include hf

theorem clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F') :
    ChartSmooth J χ fun z θ => L (f z θ) :=
  fun ψ hψ => L.contDiff.comp_contDiffOn (hf ψ hψ)

theorem deriv : ChartSmooth J χ
    fun z θ => fderivWithin ℝ (fun z => f z θ) (side J.carrier E) z :=
  fun ψ hψ => Patch.Smooth.D (hf ψ hψ)

theorem has (hz : z ∈ region J χ) (θ : Sphere) : HasFDerivWithinAt (fun z => f z θ)
    (fderivWithin ℝ (fun z => f z θ) (side J.carrier E) z) (side J.carrier E) z := by
  have h1 := Patch.Smooth.hasD (hf (chartAt ChartPlane θ) (chart_mem_maximalAtlas θ))
    (q := (z,chartAt ChartPlane θ θ)) ⟨hz,(chartAt ChartPlane θ).map_source (mem_chart_source _ θ)⟩
  change HasFDerivWithinAt
    (fun z => f z ((chartAt ChartPlane θ).symm (chartAt ChartPlane θ θ)))
    (fderivWithin ℝ (fun z => f z ((chartAt ChartPlane θ).symm (chartAt ChartPlane θ θ)))
      (side J.carrier E) z) (side J.carrier E) z at h1
  rwa [(chartAt ChartPlane θ).left_inv (mem_chart_source _ θ)] at h1

theorem continuousOn :
    ContinuousOn (fun q : (ℝ × E) × Sphere => f q.1 q.2) (region J χ ×ˢ univ) := by
  rintro ⟨z,θ⟩ ⟨hz,-⟩
  let ψ := chartAt ChartPlane θ
  have hθ : θ ∈ ψ.source := mem_chart_source _ θ
  have h1 : ContinuousOn (fun q : (ℝ × E) × ChartPlane => f q.1 (ψ.symm q.2))
      (region J χ ×ˢ ψ.target) := ContDiffOn.continuousOn (hf ψ (chart_mem_maximalAtlas θ))
  have h2 : ContinuousOn (fun q : (ℝ × E) × Sphere => (q.1,ψ q.2)) (region J χ ×ˢ ψ.source) :=
    continuousOn_fst.prodMk (ψ.continuousOn.comp continuousOn_snd fun q hq => hq.2)
  have h3 := h1.comp h2 fun q hq => ⟨hq.1,ψ.map_source hq.2⟩
  have h4 : ContinuousOn (fun q : (ℝ × E) × Sphere => f q.1 q.2) (region J χ ×ˢ ψ.source) :=
    h3.congr fun q hq => by simp only [Function.comp_apply,ψ.left_inv hq.2]
  refine (h4 (z,θ) ⟨hz,hθ⟩).mono_of_mem_nhdsWithin ?_
  have h5 : (univ : Set (ℝ × E)) ×ˢ ψ.source ∈ 𝓝 (z,θ) :=
    prod_mem_nhds univ_mem (ψ.open_source.mem_nhds hθ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h5] with q h6 h7
  exact ⟨h6.1,h7.2⟩

theorem slice (hz : z ∈ region J χ) : Continuous (f z) :=
  continuousOn_univ.mp (hf.continuousOn.comp (f := fun θ => (z,θ))
    (continuousOn_const.prodMk continuousOn_id) fun _ _ => ⟨hz,mem_univ _⟩)

theorem bounded (hz : z ∈ region J χ) : ∃ C, ∀ᶠ w in 𝓝[region J χ] z, ∀ θ, ‖f w θ‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ (X := Sphere)).exists_bound_of_continuousOn
    (hf.slice hz).continuousOn
  refine ⟨C+1,?_⟩
  have h1 : ∀ᶠ w in 𝓝 z, ∀ θ ∈ (univ : Set Sphere), w ∈ region J χ → ‖f w θ‖ ≤ C+1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
    have h2 : Tendsto (fun q : (ℝ × E) × Sphere => ‖f q.1 q.2‖) (𝓝[region J χ ×ˢ univ] (z,θ))
        (𝓝 ‖f z θ‖) := (hf.continuousOn (z,θ) ⟨hz,mem_univ _⟩).norm
    have h3 := h2.eventually_lt_const (lt_of_le_of_lt (hC θ (mem_univ _)) (lt_add_one C))
    filter_upwards [eventually_nhdsWithin_iff.mp h3] with q h4 h5
    exact (h4 ⟨h5,mem_univ _⟩).le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h1] with w h2 h3 θ
  exact h3 θ (mem_univ _) h2

end ChartSmooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : ℝ × E → Sphere → ℝ}
    {a : ℝ × E → Sphere → V} {Q : Set Space} {h : Space → ℂ} (d : Datum Q h) (hQ : Support Q)
    (hφ : ChartSmooth J χ φ) (ha : ChartSmooth J χ a)
include d hQ hφ ha

/-- A synthesis with jointly smooth phase and amplitude is continuous up to the caps. -/
theorem chart_continuousOn : ContinuousOn (fun z => synthesis (φ z) (a z) h) (region J χ) :=
  fun z hz => by
  obtain ⟨C,hC⟩ := ha.bounded hz
  refine synthesis_continuousWithinAt d hQ ?_ ?_ hC (fun θ => ?_) fun θ => ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw using (hφ.slice hw).measurable
  · filter_upwards [self_mem_nhdsWithin] with w hw using (ha.slice hw).stronglyMeasurable
  · exact (hφ.has hz θ).continuousWithinAt.mono inter_subset_left
  · exact (ha.has hz θ).continuousWithinAt.mono inter_subset_left

/-- Differentiation of such a synthesis at an interior time. -/
theorem chart_derivative (ht : z.1 ∈ interior J.carrier) (hx : z.2 ∈ χ.target) :
    ∃ L : ℝ × E →L[ℝ] V, HasFDerivAt (fun z => synthesis (φ z) (a z) h) L z ∧ ∀ X, L X =
      synthesis (φ z) (fun θ => fderivWithin ℝ (fun w => a w θ) (side J.carrier E) z X) h +
        synthesis (φ z) (fun θ => (Complex.I *
          ((fderivWithin ℝ (fun w => φ w θ) (side J.carrier E) z X : ℝ) : ℂ)) • a z θ)
            (radiusMul h) := by
  have hn : region J χ ∈ 𝓝 z := region_interior ht hx
  have hz : z ∈ region J χ := mem_of_mem_nhds hn
  obtain ⟨A,hA⟩ := ha.bounded hz
  obtain ⟨B,hB⟩ := hφ.deriv.bounded hz
  obtain ⟨C,hC⟩ := ha.deriv.bounded hz
  rw [nhdsWithin_eq_nhds.mpr hn] at hA hB hC
  refine synthesis_hasFDerivAt (C := max A (max B C)) d hQ
    (φ' := fun w θ => fderivWithin ℝ (fun w => φ w θ) (side J.carrier E) w)
    (a' := fun w θ => fderivWithin ℝ (fun w => a w θ) (side J.carrier E) w) ?_ ?_
    (hφ.deriv.slice hz).stronglyMeasurable (ha.deriv.slice hz).stronglyMeasurable ?_ ?_
  · filter_upwards [hn] with w hw using (hφ.slice hw).measurable
  · filter_upwards [hn] with w hw using (ha.slice hw).stronglyMeasurable
  · filter_upwards [hA,hB,hC] with w h1 h2 h3 θ
    exact ⟨(h1 θ).trans (le_max_left _ _),
      (h2 θ).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h3 θ).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [eventually_mem_nhds_iff.mpr hn] with w hw θ
    have h1 : side J.carrier E ∈ 𝓝 w := mem_of_superset hw inter_subset_left
    exact ⟨(hφ.has (mem_of_mem_nhds hw) θ).hasFDerivAt h1,
      (ha.has (mem_of_mem_nhds hw) θ).hasFDerivAt h1⟩

end Charts

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

/-- Composition of a complex tensor with real endomorphisms, linear over the complex numbers. -/
def pullC (A : Fin r → V →L[ℝ] V) : (V [×r]→L[ℝ] ℂ) →L[ℂ] (V [×r]→L[ℝ] ℂ) where
  toFun F := F.compContinuousLinearMap A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) A).continuous

/-- The slot sum as a complex linear map. -/
def slotL (B : V →L[ℝ] V) : (V [×r]→L[ℝ] ℂ) →L[ℂ] (V [×r]→L[ℝ] ℂ) :=
  ∑ i, pullC (update (fun _ => .id ℝ V) i B)

theorem slotL_apply (B : V →L[ℝ] V) (F : V [×r]→L[ℝ] ℂ) : slotL B F = slotSum B F := by
  rw [slotL,sum_apply]
  rfl

end Linear

section Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : Sphere → ℝ} {a b : Sphere → V}
    {h : Space → ℂ}

theorem synthesis_add (ha : Integrable (integrand φ a h) volume)
    (hb : Integrable (integrand φ b h) volume) :
    synthesis φ (fun θ => a θ + b θ) h = synthesis φ a h + synthesis φ b h := by
  simpa only [one_smul] using synthesis_amplitude ha hb 1 1

theorem synthesis_sub (ha : Integrable (integrand φ a h) volume)
    (hb : Integrable (integrand φ b h) volume) :
    synthesis φ (fun θ => a θ - b θ) h = synthesis φ a h - synthesis φ b h := by
  simpa only [one_smul,neg_smul,← sub_eq_add_neg] using synthesis_amplitude ha hb 1 (-1)

end Synthesis

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere)) {r : ℕ}
    {T : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℝ} {χ : OpenPartialHomeomorph M E} {p : ℝ × M}
    {Q : Set Space} {h : Space → ℂ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem phase_chart (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ChartSmooth J χ fun z θ => P.u (z.1,χ.symm z.2,θ) := fun _ hψ =>
  ContDiffOn.mono (P.smooth_uIn hχ hψ) (prod_mono_right fun _ h => ⟨h,mem_univ _⟩)

variable {P}

theorem tensor_chart (hT : P.JointTensor T) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ChartSmooth J χ fun z θ => repT χ (fun p => T p θ) z := fun ψ hψ =>
  ContDiffOn.mono (hT χ hχ ψ hψ) (prod_mono_right fun _ h => ⟨h,mem_univ _⟩)

theorem tensor_fibre (hT : P.JointTensor T) (hp : p.1 ∈ J.carrier) : Continuous (T p) := by
  have h1 := (tensor_chart hT (preferred_atlas p)).slice (point_region hp)
  simpa only [repT_preferred] using h1

variable (P) in
theorem phase_fibre (hp : p.1 ∈ J.carrier) : Continuous fun θ => P.u (p.1,p.2,θ) := by
  have h1 := (phase_chart P (preferred_atlas p)).slice (point_region hp)
  have h2 : (preferred (E := E) p).symm (preferred p p.2) = p.2 :=
    (preferred p).left_inv (preferred_source p)
  simpa only [coords,h2] using h1

variable (d : Datum Q h) (hQ : Support Q)
include d hQ

variable (P) in
theorem fibre_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {a : Sphere → V}
    (ha : Continuous a) (hp : p.1 ∈ J.carrier) :
    Integrable (integrand (fun θ => P.u (p.1,p.2,θ)) a h) volume := by
  obtain ⟨C,hC⟩ := (isCompact_univ (X := Sphere)).exists_bound_of_continuousOn ha.continuousOn
  exact d.integrand_integrable hQ (phase_fibre P hp).measurable ha.stronglyMeasurable
    fun θ => hC θ (mem_univ _)

/-- The chart components of a tensor integral. -/
theorem repC_field (hT : P.JointTensor T) {z : ℝ × E} (hz : z ∈ region J χ) :
    repC χ (field P (fun p θ => cx (T p θ)) h) z =
      synthesis (fun θ => P.u (z.1,χ.symm z.2,θ)) (fun θ => cx (repT χ (fun p => T p θ) z)) h := by
  have h1 : ((z.1,χ.symm z.2) : ℝ × M).1 ∈ J.carrier := hz.1.1
  exact synthesis_map (pullC fun _ => (frame χ (z.1,χ.symm z.2)).inverse)
    (fibre_integrable P d hQ (cx.continuous.comp (tensor_fibre hT h1)) h1)

/-- A tensor integral with a jointly smooth kernel is continuous on the closed slab. -/
theorem field_continuousOn (hT : P.JointTensor T) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContinuousOn (repC χ (field P (fun p θ => cx (T p θ)) h)) (region J χ) :=
  (chart_continuousOn d hQ (phase_chart P hχ) ((tensor_chart hT hχ).clm cx)).congr
    fun _ hz => repC_field d hQ hT hz

end Curvature.Aggregation.PhaseTransport
