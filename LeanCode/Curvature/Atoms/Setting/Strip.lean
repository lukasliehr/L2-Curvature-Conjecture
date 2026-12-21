import Curvature.Atoms.Setting.Slab
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Geometry.TimeCut.Restriction
import Curvature.Geometry.TimeCut.LeafGeometry
import Curvature.Geometry.TimeCut.LeafGeometry.Distance
import Curvature.Geometry.TimeCut.Transport

/-!
# Framed geometry on the birth strip of a face

Definition 105.2 (`st:bobo6:setting`), verification 1–2. The cut is
the literal subtype of points over the new interval. Its clock remains
the original one. Metric, frame, lapse, second form, completeness, trace,
normal curves and Cauchy levels all use the same induced atlas.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.FramedSlab

open Harmonic (X)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "E₄" => (EuclideanSpace ℝ (Fin 4))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {t : M → ℝ} {K : Time.Domain}

/-- The coordinate differential of the inclusion is invertible up to
the new caps, so its inverse supplies smooth components of the frame. -/
theorem smooth_restrict (C : TimeCut.Structure A t K)
    {Y : ∀ p : M, TangentSpace A p} (hY : SmoothField A Y) :
    letI := C.charts
    ∀ Z : ∀ p : Cut t K, TangentSpace A p,
      (∀ p, mfderiv A A Subtype.val p (Z p) = Y p.val) → SmoothField A Z := by
  letI := C.charts
  letI := C.manifold
  intro Z hZ p q hp
  have hm := mem_extChartAt_source (I := A) p.val
  obtain ⟨f,U,D⟩ := C.extensions p q p.val hp hm
  obtain ⟨y,V,H⟩ := hY _ _ hm
  have hd : Function.Injective (fderiv ℝ f (extChartAt A q p)) := by
    intro u v
    obtain ⟨u,rfl⟩ := (chartD_invertible A hp).surjective u
    obtain ⟨v,rfl⟩ := (chartD_invertible A hp).surjective v
    intro e
    rw [D.deriv hp D.mem (C.smooth.mdifferentiable (by simp) _),
      D.deriv hp D.mem (C.smooth.mdifferentiable (by simp) _)] at e
    exact congrArg _ ((C.invertible p).injective ((chartD_invertible A hm).injective e))
  let B := {L : E₄ →L[ℝ] E₄ | L.IsInvertible}
  have hb : IsOpen B := ContinuousLinearEquiv.isOpen
  have hi : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse B :=
    hb.contDiffOn_iff.mpr fun _ h => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h
  have df := D.smooth.fderiv_of_isOpen D.isOpen (m := ∞) (by simp)
  let W := (U ∩ f ⁻¹' V) ∩ (fderiv ℝ f) ⁻¹' B
  have ho : IsOpen W := (df.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (D.smooth.continuousOn.isOpen_inter_preimage D.isOpen H.isOpen) hb
  have hw : extChartAt A q p ∈ W := by
    refine ⟨⟨D.mem, ?_⟩, ?_⟩
    · rw [mem_preimage, D.agrees p hp D.mem]
      exact H.mem
    · exact ⟨(LinearEquiv.ofInjectiveEndo _ hd).toContinuousLinearEquiv, rfl⟩
  refine ⟨fun z => (fderiv ℝ f z).inverse (y (f z)), W, ho, hw,
    (hi.comp (df.mono fun _ hz => hz.1.1) inter_subset_right).clm_apply
      (H.smooth.comp (D.smooth.mono fun _ hz => hz.1.1) (fun _ hz => hz.1.2)), ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (extChartAt A q).surjOn hz.1
  have hv : f (extChartAt A q w) ∈ V := hz.2.1.2
  rw [D.agrees w hw hz.2.1.1] at hv
  have hD : (fderiv ℝ f (extChartAt A q w)).IsInvertible := hz.2.2
  apply hD.injective
  rw [hD.self_apply_inverse, vectorEntry_apply hw,
    D.deriv hw hz.2.1.1 (C.smooth.mdifferentiable (by simp) _), hZ,
    D.agrees _ hw hz.2.1.1, H.eval (D.mapsTo _ hw hz.2.1.1) hv]

variable {g : BilinearField A M}
    {J : Time.Domain} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : FramedSlab g J t a b o) {u : ℝ} [T2Space M]

include h

/-- Cut at any birth time strictly below the final cap. -/
theorem strip (hu : a ≤ u) (hub : u < b) :
    let D := Time.Domain.closedInterval hub
    let hD : D.carrier ⊆ J.carrier := (Icc_subset_Icc_left hu).trans h.slab.interval.ge
    let C := TimeCut.restrict h.slab.space (K := D) hD
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := D) (J := J) hD
    letI := leafManifold (t := t) (K := D) (J := J) hD
    ∃ B : FramedSlab (C.metric g) D (restricted t D) u b
      (C.temporalSpace h.slab.space hD).slab.orientation,
      ∀ p i, mfderiv A A Subtype.val p (B.frame p i) = h.frame p.val i := by
  intro D hD C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := D) (J := J) hD
  letI := leafManifold (t := t) (K := D) (J := J) hD
  have ha : a ∈ J.carrier := h.slab.interval.ge (left_mem_Icc.mpr h.slab.lt.le)
  let P := h.slab.parametrization ⟨a,ha⟩
  let B := C.temporalSpace h.slab.space hD
  have hs : MaximalSlab (C.metric g) D (restricted t D) u b B.slab.orientation := by
    refine ⟨rfl,C.atlas,B.slab.metric,?_,C.smooth_clock h.slab.clock,B.onto,
      B.slab.timelike,B.slab.negative_gradient_future,?_,?_,?_⟩
    · have hv := C.vacuum h.slab.metric
        ((h.slab.metric.toSmoothMetric.vacuumOn_univ).mpr h.slab.vacuum)
      exact fun p => hv p (mem_univ _)
    · intro s
      exact ⟨B.slab.smooth s,B.slab.slice_metric s,
        C.leaf_complete h.slab.space hD s (h.slab.level _).complete,
        C.leaf_maximal h.slab.space P hD s (h.slab.level _).maximal,
        C.leaf_lapse h.slab.space hD s (h.slab.level _).normalized⟩
    · intro s W γ hγ
      simpa only [sub_left_inj] using
        C.cauchy h.slab.space P hD h.slab.cauchy_time s.property W γ hγ
    · intro p
      obtain ⟨γ,hp,_,hc,hv⟩ := (C.parametrization h.slab.space P hD).normal_line p
      exact ⟨γ,hp,hc,hv⟩
  let e (p : Cut t D) := (h.frame p.val).map (C.invertible p).choose.symm.toLinearEquiv
  have he (p : Cut t D) (i : Fin 4) :
      mfderiv A A Subtype.val p (e p i) = h.frame p.val i := by
    rw [← (C.invertible p).choose_spec]
    exact (C.invertible p).choose.apply_symm_apply _
  refine ⟨⟨hs,(sub_le_sub_left hu b).trans h.duration,e,?_,?_,?_,?_⟩,he⟩
  · intro p i k
    rw [ContinuousLinearMap.toBilinForm_apply,C.metric_apply,he,he]
    exact h.orthonormal _ _ _
  · intro p
    apply (C.invertible p).injective
    rw [he,h.first]
    exact (C.normal h.slab.metric h.slab.slab.clock p).symm
  · exact fun i => smooth_restrict C (h.smooth i) _ fun p => he p i
  · intro p
    exact (C.lapse h.slab.metric h.slab.slab.clock p).symm ▸ h.lapse_bounds p.val

end Curvature.Atoms.FramedSlab
