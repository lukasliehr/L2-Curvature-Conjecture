import Curvature.Registration.Identification.Chart
import Curvature.Registration.Physical.Basic
import Curvature.Geometry.Temporal.Along

/-!
# The isometry equations on the full normal segment

The velocity of the image is computed from an ambient germ. The smooth
dependence of this image along the normal line gives continuity of the
normal derivative, since it is the real-time derivative divided by
the positive lapse. The cutoff identity can thus be passed to either
end without any endpoint tilt assumption.

See `st:registration:identification`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Identification

open Scalar (Target LineAt LinearAt)
open Chart (Form IsMetricOn christoffel)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,Target)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {Z : M → Target} {G : Target → Form Target}
    {V U₁ : Set Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {u s r : ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [IsManifold I ∞ M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {T : ℝ} {γ : BilinearField S N} {x : N}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Temporal.Leaf J t s)]
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)
    {A ν : Target → Target}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}


include h in
theorem image_derivative (hsub : Icc u s ⊆ J.carrier) (hr : r ∈ Icc u s)
    (hZ : SmoothAt I Z (F (r,x))) :
    HasDerivWithinAt (fun τ => Z (F (τ,x))) (mvfderiv I Z (F (r,x))
      (normalVelocity I g t (F (r,x)))) (Icc u s) r := by
  let p := F (r,x)
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨φ,W,D⟩ := hZ
  have hd := (h.param.velocity _ (hsub hr) x p hp).mono hsub
  have hφ := (D.smooth.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt (by simp)
  have he := hφ.hasFDerivAt.comp_hasDerivWithinAt r hd
  rw [← chart_deriv D hp D.mem]
  apply he.congr_of_eventuallyEq_of_mem _ hr
  filter_upwards [((h.param.curve_continuous x).mono hsub _ hr).eventually
    (extChartAt_source_mem_nhds' hp),hd.continuousWithinAt.eventually
      (D.isOpen.mem_nhds D.mem)] with τ hτ hw
  exact (chart_value D hτ hw).symm

include hs in
theorem image_smooth (hsub : Icc u s ⊆ J.carrier)
    (hZ : ∀ τ ∈ Icc u s, SmoothAt I Z (F (τ,x))) :
    ContDiffOn ℝ ∞ (fun τ => Z (F (τ,x))) (Icc u s) := by
  intro r hr
  let p := F (r,x)
  let χ := chartAt X x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨C,hm⟩ := hs.1.chart χ hc r (hsub hr) x hx p hp
  obtain ⟨φ,W,D⟩ := hZ r hr
  have hw : C.f (r,χ x) ∈ W := by rw [C.agrees _ (hsub hr) _ hx hm]; exact D.mem
  have hφ := D.smooth.contDiffAt (D.isOpen.mem_nhds hw)
  have hC : ContDiffAt ℝ ∞ (fun τ => C.f (τ,χ x)) r :=
    (C.smooth.contDiffAt (C.isOpen.mem_nhds hm)).comp r (contDiffAt_id.prodMk contDiffAt_const)
  apply (hφ.comp r hC).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (C.isOpen.mem_nhds hm)),mem_nhdsWithin_of_mem_nhds
        (hC.continuousAt.preimage_mem_nhds (D.isOpen.mem_nhds hw))] with τ hτ hR hW
  have he := C.agrees τ (hsub hτ) x hx hR
  change Z (F (τ,x)) = φ (C.f (τ,χ x))
  rw [he,chart_value D (C.maps _ (hsub hτ) _ hx hR) (by rw [← he]; exact hW)]

include hs in
theorem continuous_normal (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hZ : ∀ τ ∈ Icc u s, SmoothAt I Z (F (τ,x))) :
    ContinuousOn (fun τ => mvfderiv I Z (F (τ,x)) (normal I g t (F (τ,x)))) (Icc u s) := by
  have hl := h.space.slab.lapse_continuous.comp_continuousOn ((h.param.curve_continuous x).mono hsub)
  have hi := hl.inv₀ (fun _ _ => (h.space.slab.lapse_pos _).ne')
  have hd := (image_smooth h hs hsub hZ).continuousOn_derivWithin (uniqueDiffOn_Icc hu) (by simp)
  apply (hi.smul hd).congr
  intro τ hτ
  change _ = (lapse I g t (F (τ,x)))⁻¹ • derivWithin (fun r => Z (F (r,x))) (Icc u s) τ
  rw [(image_derivative h hsub hτ (hZ τ hτ)).derivWithin (uniqueDiffOn_Icc hu _ hτ),
    normalVelocity,map_smul,inv_smul_smul₀ (h.space.slab.lapse_pos _).ne']

include h in
theorem linear_at (hG : IsMetricOn G V) (hV : U₁ ⊆ V) (he : EqOn B (christoffel G) U₁)
    (hB : Continuous B) (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hZ : ∀ τ ∈ Icc u s, SmoothAt I Z (F (τ,x)))
    (hi : ∀ τ ∈ Ioo u s, IsometryAt I g G U₁ Z (F (τ,x))) (hr : r ∈ Icc u s) :
    LinearAt h.space.slab.metric.toSmoothMetric (fun τ => F (τ,x))
      (fun τ => Z (F (τ,x))) (fun τ => mvfderiv I Z (F (τ,x))) B
      (mvfderiv I Z (F (r,x)) (normalVelocity I g t (F (r,x)))) (Icc u s) r := by
  have hdim : finrank ℝ E = finrank ℝ Target := by
    rw [h.space.slab.dimension]
    simp [Target,Einstein.X]
  exact linear_at_curve (γ := fun τ => F (τ,x)) hG hV he hB hdim
    h.space.slab.metric.toSmoothMetric h.space.atlas hu hr
    ((h.param.curve_continuous x).mono hsub _ hr)
    ((h.param.velocity _ (hsub hr) x _ (mem_extChartAt_source _)).mono hsub)
    (hZ r hr) hi

include hs in
theorem line_at (hG : IsMetricOn G V) (hV : U₁ ⊆ V) (he : EqOn B (christoffel G) U₁)
    (hA : Continuous A) (hB : Continuous B)
    (hfix : ∀ y ∈ U₁, ∀ w, G y w w = -1 → G y w (ν y) ≤ 0 → -G y w (ν y) ≤ 5 → A w = w)
    (hu : u < s) (hsub : Icc u s ⊆ J.carrier)
    (hZ : ∀ τ ∈ Icc u s, SmoothAt I Z (F (τ,x)))
    (hi : ∀ τ ∈ Ioo u s, IsometryAt I g G U₁ Z (F (τ,x)))
    (hfuture : ∀ τ ∈ Ioo u s, G (Z (F (τ,x)))
      (mvfderiv I Z (F (τ,x)) (normal I g t (F (τ,x)))) (ν (Z (F (τ,x)))) ≤ 0)
    (htilt : ∀ τ ∈ Ioo u s, -G (Z (F (τ,x)))
      (mvfderiv I Z (F (τ,x)) (normal I g t (F (τ,x)))) (ν (Z (F (τ,x)))) ≤ 5)
    (hr : r ∈ Icc u s) :
    LineAt h.space.slab.metric.toSmoothMetric t (fun τ => F (τ,x))
      (fun τ => Z (F (τ,x))) (fun τ => mvfderiv I Z (F (τ,x))) A B (Icc u s) r := by
  let w := fun τ => mvfderiv I Z (F (τ,x)) (normal I g t (F (τ,x)))
  have hc : ContinuousOn w (Icc u s) := continuous_normal h hs hu hsub hZ
  have heq : EqOn (A ∘ w) w (Ioo u s) := by
    intro τ hτ
    apply hfix _ (hi τ hτ).1 _ _ (hfuture τ hτ) (htilt τ hτ)
    exact ((hi τ hτ).2.self_of_nhds _ _).symm.trans (h.space.slab.unit _)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp
    (show r ∈ closure (Ioo u s) by rwa [closure_Ioo hu.ne])
  have ht := ((hc r hr).mono (Ioo_subset_Icc_self (a := u) (b := s))).tendsto
  have hh : A (w r) = w r := tendsto_nhds_unique
    ((hA.continuousAt.tendsto.comp ht).congr' (heq.eventuallyEq_of_mem self_mem_nhdsWithin)) ht
  have he' : lapse I g t (F (r,x)) • A (w r) =
      mvfderiv I Z (F (r,x)) (normalVelocity I g t (F (r,x))) := by
    rw [hh,normalVelocity,map_smul]
  change HasDerivWithinAt _ (lapse I g t (F (r,x)) • A (w r)) _ _ ∧
    LinearAt _ _ _ _ _ (lapse I g t (F (r,x)) • A (w r)) _ _
  rw [he']
  exact ⟨image_derivative h hsub hr (hZ r hr),linear_at h hG hV he hB hu hsub hZ hi hr⟩

end Curvature.Registration.Identification
