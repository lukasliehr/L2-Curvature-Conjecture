import Curvature.Registration.WaveHit.Section
import Curvature.Geometry.InclusionScaling

/-!
# The wave height and the terminal normal

In `st:fd217-1:wave-hit`, the cap is horizontal. The preimage of
the coordinate time axis is a future unit vector orthogonal to the
terminal leaf, hence its prescribed normal. Bounds on the vertical
derivative extend to increments on the entire closed interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)
open Temporal (Leaf inclusion)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)
local notation "B" => 𝓘(ℝ,Temporal.Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}
    {χ : OpenPartialHomeomorph N X}

namespace SlabChart
variable (U : SlabChart h G a χ)

theorem top_zero {p : M} (hp : p ∈ U.W) (ht : t p = b) : U.Y p 0 = 0 := by
  let c : J := ⟨b,h.interval.ge (right_mem_Icc.mpr h.lt.le)⟩
  let q : Leaf J t c := ⟨p,ht⟩
  obtain ⟨x,hx⟩ := (h.slice c).surjective q
  have he : F (b,x) = p := congrArg Subtype.val hx
  rw [← he] at hp ⊢
  rw [U.terminal x hp]
  rfl

theorem top_normal {p : M} (hp : p ∈ U.W) (ht : t p = b) :
    pushedNormal I g t U.Y p = axis 0 := by
  let c : J := ⟨b,h.interval.ge (right_mem_Icc.mpr h.lt.le)⟩
  let q : Leaf J t c := ⟨p,ht⟩
  let j := inclusion J t c
  obtain ⟨u,hu⟩ := (U.inv p hp).surjective (axis 0)
  have hy := U.into hp
  have row := U.model.row _ hy (U.top_zero hp ht)
  have hunit : g p u u = -1 := by rw [U.metric p hp,hu,row]; simp [axis]
  have hfuture : h.orientation.future p u := by
    rw [h.future_iff,U.future hp,hu]
    exact ⟨U.model.axis _ hy,U.model.axis _ hy⟩
  have hj : ContMDiff S I ∞ j := h.space.slab.smooth c
  have hnorm (v : TangentSpace S q) : g p u (mfderiv S I j q v) = 0 := by
    let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
    have he : L ∘ U.Y ∘ j =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (show j q ∈ U.W from hp))] with x hx
      exact U.top_zero hx x.property
    have hm := mfderiv_comp_apply q (U.smooth.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) q) v
    have hs := projection_deriv ((U.smooth.comp hj).mdifferentiable (by simp) q) L v
    rw [mvfderiv,he.mfderiv_eq,mfderiv_const] at hs
    rw [U.metric p hp,hu,row]
    change (0:ℝ) = L (mfderiv S A (U.Y ∘ j) q v) at hs
    rw [hm] at hs
    exact neg_eq_zero.mpr hs.symm
  have he : u = normal I g t p := (h.space.spacelike c).normal_unique q u hunit hnorm hfuture
  rw [pushedNormal,← he,hu]

theorem height_bound {z : X} (hz : z ∈ ball (0:X) 3) :
    ContinuousOn (fun v => U.height (v,z)) (Icc 0 b) ∧
    StrictMonoOn (fun v => U.height (v,z)) (Icc 0 b) ∧
    U.height (b,z) = 0 ∧ ∀ v ∈ Icc 0 b, -2*(b-v) ≤ U.height (v,z) := by
  have hc : ContinuousOn (fun v => U.height (v,z)) (Icc 0 b) :=
    U.sectionOn.height_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hv => ⟨hv,hz⟩)
  have ht : (b,z) ∈ strip b := ⟨right_mem_Icc.mpr h.lt.le,hz⟩
  have he : U.height (b,z) = 0 := U.top_zero (U.D_spec ht).1 (U.sectionOn.time _ ht)
  have hd (v) (hv : v ∈ interior (Icc 0 b)) := U.vertical hz (v := v)
    (by rwa [interior_Icc] at hv)
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (fun v hv => (hd v hv).1),
    he,fun v hv => ?_⟩
  have hh := (convex_Icc (0:ℝ) b).image_sub_le_mul_sub_of_deriv_le hc
    (fun u hu => (differentiableAt_of_deriv_ne_zero (hd u hu).1.ne').differentiableWithinAt)
    (fun u hu => (hd u hu).2) v hv b (right_mem_Icc.mpr h.lt.le) hv.2
  linarith

end SlabChart
end Curvature.Registration.WaveHit
