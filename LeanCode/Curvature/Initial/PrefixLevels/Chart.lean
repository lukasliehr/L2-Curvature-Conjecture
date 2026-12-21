import Curvature.Initial.PrefixLevels.Phase

/-!
# A single global chart on each leaf

Lemma 53.15 (`st:fe067-1:prefix-levels`).
Compose the inverse labels with a linear identification. Its
slice chart has horizontal projection as the coordinate map.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixLevels
open Parabolic IsManifold
open Parabolic.Graph (Field Ambient Label Plane Φ strip phase labels horizontal)

variable {J : Set ℝ} {f : Label → ℝ} {s : ℝ} {g k : Field}
    (h : Graph.Rising J f) (L : Ambient ≃L[ℝ] Label)

def chart (h : Graph.Rising J f) (L : Ambient ≃L[ℝ] Label) :
    OpenPartialHomeomorph Ambient Ambient where
  toFun := L.symm ∘ labels J f
  invFun := Φ f ∘ L
  source := Graph.image J f
  target := L ⁻¹' strip J
  map_source' x hx := by
    change L (L.symm (labels J f x)) ∈ strip J
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Graph.labels_mem hx
  map_target' y hy := ⟨L y,hy,rfl⟩
  left_inv' x hx := by
    rw [Function.comp_apply,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact Graph.labels_right hx
  right_inv' y hy := by
    rw [Function.comp_apply,Function.comp_apply,h.time.labels_left h.positive hy,
      ContinuousLinearEquiv.symm_apply_apply]
  open_source := h.open_image
  open_target := h.open_strip.preimage L.continuous
  continuousOn_toFun := L.symm.continuous.comp_continuousOn h.smooth_labels.continuousOn
  continuousOn_invFun := h.smooth_Φ.continuousOn.comp L.continuous.continuousOn (fun _ hx => hx)

def adapted (h : Graph.Rising J f) (L : Ambient ≃L[ℝ] Label) :
    Coarea.AdaptedChart (Graph.image J f) (phase 0 J f) L where
  chart := chart h L
  smooth := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨(L.symm.contDiff.comp_contDiffOn h.smooth_labels).contMDiffOn,
      (h.smooth_Φ.comp L.contDiff.contDiffOn (fun _ hx => hx)).contMDiffOn⟩
  subset := Subset.rfl
  coordinates := by
    intro x _
    change (L (L.symm (labels J f x))).1 = _
    rw [ContinuousLinearEquiv.apply_symm_apply,phase,zero_add]

abbrev level (J : Set ℝ) (f : Label → ℝ) (s : ℝ) :=
  LocalLevels.level (Graph.image J f) (phase 0 J f) s

def leafChart (h : Graph.Rising J f) (L : Ambient ≃L[ℝ] Label) (hs : s ∈ J) :
    OpenPartialHomeomorph (level J f s) Plane :=
  ((adapted h L).slice s).coordinates
    ⟨Φ f (s,0),⟨(s,0),⟨hs,trivial⟩,rfl⟩,by
      rw [h.time.phase_apply h.positive 0 (show (s,(0:Plane)) ∈ strip J from ⟨hs,trivial⟩),zero_add]⟩

theorem leaf_source (hs : s ∈ J) : (leafChart h L hs).source = univ :=
  eq_univ_of_forall fun x => x.property.1

theorem leaf_target (hs : s ∈ J) : (leafChart h L hs).target = univ := by
  apply eq_univ_of_forall
  intro y
  change L (L.symm (s,y)) ∈ strip J
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hs,trivial⟩

theorem leaf_forward (hs : s ∈ J) (x : level J f s) :
    leafChart h L hs x = horizontal x.val := by
  change (L (L.symm (labels J f x.val))).2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Graph.labels_horizontal x.property.1

theorem leaf_inverse (hs : s ∈ J) (y : Plane) :
    ((leafChart h L hs).symm y).val = Φ f (s,y) := by
  have hy : y ∈ (leafChart h L hs).target := by rw [leaf_target]; trivial
  have H := (leafChart h L hs).right_inv hy
  rw [leaf_forward] at H
  let x := (leafChart h L hs).symm y
  have hf : (labels J f x.val).1 = s := by
    have e : phase 0 J f x.val = s := x.property.2
    rwa [phase,zero_add] at e
  have he : labels J f x.val = (s,y) :=
    Prod.ext hf ((Graph.labels_horizontal x.property.1).trans H)
  exact (Graph.labels_right x.property.1).symm.trans (congrArg (Φ f) he)

theorem leaf_atlas (d : Local.SmoothData g k) (hs : s ∈ J) :
    letI := ((data h d).embedded s).charted
    leafChart h L hs ∈ maximalAtlas 𝓘(ℝ,Plane) ∞ (level J f s) := by
  letI := ((data h d).embedded s).charted
  unfold leafChart
  exact (adapted h L).slice_atlas ((data h d).embedded s) _

end Curvature.Initial.PrefixLevels
