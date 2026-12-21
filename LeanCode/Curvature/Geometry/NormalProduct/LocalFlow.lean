import Curvature.Geometry.NormalProduct.LocalFlow.Existence

/-!
# Uniqueness of normal orbits through the time faces

For `st:main:normal-product`, project both orbits into a common local
chart on a small subinterval. The Euclidean uniqueness argument is
valid on arbitrary intervals. Its local conclusion makes the equality
set open in the overlap, while Hausdorffness gives closedness.
-/

open Filter Module Set Manifold IsManifold Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Orbit
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {J : Time.Domain}
    {g : BilinearField I M} [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] {D D' : Set ℝ} {γ η : ℝ → M}
    (hγ : Orbit I g t D γ) (hη : Orbit I g t D' η)
    (h : Space I g J t) (ht : SmoothScalar I t)
    (hc : D.OrdConnected) (hc' : D'.OrdConnected)
include hγ hη h ht hc hc'

theorem eventuallyEq {s : ℝ} (hs : s ∈ D) (hs' : s ∈ D') (he : γ s = η s) :
    γ =ᶠ[𝓝[D ∩ D'] s] η := by
  obtain ⟨c⟩ := h.clockChart ht (γ s)
  obtain ⟨U,V,ho,hm,_,hv,hv'⟩ := c.velocity_extension h.slab.metric.toSmoothMetric ht h.slab.timelike
  let B := c.e.source ∩ c.e ⁻¹' U
  have hb : IsOpen B := c.continuous.isOpen_inter_preimage c.open_source ho
  have h₀ : γ s ∈ B := ⟨c.mem,hm⟩
  have h₁ : ∀ᶠ x in 𝓝[D ∩ D'] s, γ x ∈ B :=
    ((hγ.path.continuousOn s hs).mono inter_subset_left).eventually (hb.mem_nhds h₀)
  have h₂ : ∀ᶠ x in 𝓝[D ∩ D'] s, η x ∈ B :=
    ((hη.path.continuousOn s hs').mono inter_subset_right).eventually (hb.mem_nhds (he ▸ h₀))
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhdsWithin_iff.mp (h₁.and h₂)
  let A := ball s r ∩ (D ∩ D')
  have hm' : s ∈ A := ⟨mem_ball_self hr,hs,hs'⟩
  have hi : A.OrdConnected := (convex_ball s r).ordConnected.inter (hc.inter hc')
  have hf := c.project hv' hγ (D' := A) (fun _ hz => hz.2.1) ⟨s,hm'⟩ hi
    (fun _ hz => (hB hz).1)
  have hg := c.project hv' hη (D' := A) (fun _ hz => hz.2.2) ⟨s,hm'⟩ hi
    (fun _ hz => (hB hz).2)
  have heq := hf.unique hg ho (Optical.spatialRegular_of_smooth ho hv) le_top hm'
    (congrArg (fun q => (c.e q).2) he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hr),self_mem_nhdsWithin] with x hx hx'
  obtain ⟨ha,hb⟩ := hB ⟨hx,hx'⟩
  apply c.e.injOn ha.1 hb.1
  exact Prod.ext (by rw [c.time _ ha.1,c.time _ hb.1,hγ.level _ hx'.1,hη.level _ hx'.2])
    (heq (show x ∈ A from ⟨hx,hx'⟩))

theorem agree [T2Space M] {s : ℝ} (hs : s ∈ D) (hs' : s ∈ D') (he : γ s = η s) :
    EqOn γ η (D ∩ D') := by
  let A := D ∩ D'
  letI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp
    (hc.inter hc').isPreconnected
  let S := {r : A | γ r = η r}
  have hclosed : IsClosed S := isClosed_eq (hγ.path.continuousOn.mono inter_subset_left).restrict
    (hη.path.continuousOn.mono inter_subset_right).restrict
  have hopen : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun r hr => ?_
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhdsWithin_iff.mp
      (hγ.eventuallyEq hη h ht hc hc' r.property.1 r.property.2 hr)
    exact ⟨d,hd,fun u hu => hd' ⟨hu,u.property⟩⟩
  have hall := (show IsClopen S from ⟨hclosed,hopen⟩).eq_univ ⟨⟨s,hs,hs'⟩,he⟩
  intro r hr
  exact show (⟨r,hr⟩ : A) ∈ S from hall.symm ▸ mem_univ _

end Curvature.Temporal.Orbit
