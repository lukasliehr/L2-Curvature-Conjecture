import Curvature.Optical.AngularGeometry.SlabChange

/-!
# Differentials and covariant derivatives of fields on a normal product

For `st:fm114-1:geometry`. Fields are functions on `ℝ × Σ` with values in the tangent spaces
`ℝ × T_xΣ` or in their tensors. Their derivatives at a point are computed in the preferred chart
at this point. Here the same coordinate formulas are proved in every product chart.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Chart (Form Lin slotAction)
open ClosedData (coords)
open Slab (side coord change)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    {χ ξ : OpenPartialHomeomorph M E} {p : ℝ × M} {r : ℕ}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The components of a covariant tensor field in a product chart. -/
def repT (χ : OpenPartialHomeomorph M E) (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (z : ℝ × E) :
    (ℝ × E) [×r]→L[ℝ] ℝ :=
  pull (frame χ (z.1,χ.symm z.2)).inverse (T (z.1,χ.symm z.2))

/-- The relatively open part of the slab covered by a chart. -/
def region (J : Time.Domain) (χ : OpenPartialHomeomorph M E) : Set (ℝ × E) :=
  side J.carrier E ∩ univ ×ˢ χ.target

variable (J E) in
/-- Smooth functions on the slab, up to the included endpoints. -/
def SmoothFunction (f : ℝ × M → F) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓢 ∞ M, ContDiffOn ℝ ∞ (coord χ f) (region J χ)

variable (J) in
/-- Smooth vector fields on the slab, up to the included endpoints. -/
def SmoothVector (Y : ℝ × M → ℝ × E) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓢 ∞ M, ContDiffOn ℝ ∞ (rep χ Y) (region J χ)

variable (J) in
/-- Smooth covariant tensor fields on the slab, up to the included endpoints. -/
def SmoothTensor (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓢 ∞ M, ContDiffOn ℝ ∞ (repT χ T) (region J χ)

variable [FiniteDimensional ℝ E]

/-- The covariant derivative of a tensor in a product chart. -/
def covTIn (D : NormalSlab J E M) (χ : OpenPartialHomeomorph M E)
    (T : ℝ × E → (ℝ × E) [×r]→L[ℝ] ℝ) (z : ℝ × E) : Lin (ℝ × E) ((ℝ × E) [×r]→L[ℝ] ℝ) :=
  fderivWithin ℝ T (side J.carrier E) z -
    ((slotAction (E := ℝ × E) r).flip (T z)).comp (D.ΓIn χ z)

/-- The covariant derivative of a tensor field. -/
def covT (D : NormalSlab J E M) (p : ℝ × M) (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) :
    Lin (ℝ × E) ((ℝ × E) [×r]→L[ℝ] ℝ) :=
  D.covTIn (preferred p) (repT (preferred p) T) (coords (preferred p) p)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] in
theorem mem_region : coords χ p ∈ region J χ ↔ p.1 ∈ J.carrier ∧ χ p.2 ∈ χ.target := by
  simp [region,side,coords]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace E M] in
/-- Two representatives agree after a transition. -/
theorem coord_change (f : ℝ × M → F) {w : ℝ × E} (hw : χ.symm w.2 ∈ ξ.source) :
    coord χ f w = coord ξ f (change χ ξ w) := by simp [coord,change,ξ.left_inv hw]

omit [FiniteDimensional ℝ E] in
theorem rep_coords (hx : p.2 ∈ χ.source) (Y : ℝ × M → ℝ × E) :
    rep χ Y (coords χ p) = frame χ p (Y p) := by simp [rep,coords,χ.left_inv hx]

omit [FiniteDimensional ℝ E] in
theorem repT_coords (hx : p.2 ∈ χ.source) (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) :
    repT χ T (coords χ p) = pull (frame χ p).inverse (T p) := by
  simp [repT,coords,χ.left_inv hx]

omit [FiniteDimensional ℝ E] in
theorem inverse_frame (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (X : ℝ × E) :
    (frame χ p).inverse (frame χ p X) = X := by
  obtain ⟨e,he⟩ := frame_injective (p := p) hχ hx
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply X

omit [FiniteDimensional ℝ E] in
theorem frame_inverse (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (X : ℝ × E) :
    frame χ p ((frame χ p).inverse X) = X := by
  obtain ⟨e,he⟩ := frame_injective (p := p) hχ hx
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply X

omit [FiniteDimensional ℝ E] in
/-- The value of a tensor in a chart, on the images of tangent vectors. -/
theorem repT_apply (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source)
    (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (m : Fin r → ℝ × E) :
    repT χ T (coords χ p) (fun i => frame χ p (m i)) = T p m := by
  rw [repT_coords hx,pull_apply]
  exact congrArg _ (funext fun i => inverse_frame hχ hx (m i))

omit [FiniteDimensional ℝ E] in
private theorem unframe {w : ℝ × E} (hρ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hw : w ∈ side J.carrier E ∩ univ ×ˢ (χ.target ∩ χ.symm ⁻¹' ξ.source)) (X : ℝ × E) :
    fderivWithin ℝ (change χ ξ) (side J.carrier E) w (frame χ (w.1,χ.symm w.2) X) =
      frame ξ (w.1,χ.symm w.2) X := by
  have hc : coords χ (w.1,χ.symm w.2) = w := Prod.ext rfl (χ.right_inv hw.2.2.1)
  have h := transition_frame (p := (w.1,χ.symm w.2)) hρ hξ hw.1.1 (χ.map_target hw.2.2.1)
    hw.2.2.2 X
  rwa [hc] at h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] in
private theorem change_coords {w : ℝ × E} (hw : χ.symm w.2 ∈ ξ.source) :
    ((change χ ξ w).1,ξ.symm (change χ ξ w).2) = (w.1,χ.symm w.2) :=
  Prod.ext rfl (ξ.left_inv hw)

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [NormedSpace ℝ F] [NormedSpace ℝ E]
  [NormedAddCommGroup F] in
/-- Functions that agree in a chart have the same germ within the slab. -/
theorem region_near {f f' : ℝ × E → F} (h : EqOn f f' (region J χ)) {z : ℝ × E}
    (hz : z ∈ region J χ) : f =ᶠ[𝓝[side J.carrier E] z] f' := by
  filter_upwards [inter_mem_nhdsWithin (side J.carrier E)
    ((isOpen_univ.prod χ.open_target).mem_nhds hz.2)] with w hw using h hw

theorem covIn_congr (D : NormalSlab J E M) {Y Y' : ℝ × E → ℝ × E} (h : EqOn Y Y' (region J χ))
    {z : ℝ × E} (hz : z ∈ region J χ) : D.covIn χ Y z = D.covIn χ Y' z := by
  rw [covIn,covIn,(region_near h hz).fderivWithin_eq (h hz),h hz]

theorem covTIn_congr (D : NormalSlab J E M) {T T' : ℝ × E → (ℝ × E) [×r]→L[ℝ] ℝ}
    (h : EqOn T T' (region J χ)) {z : ℝ × E} (hz : z ∈ region J χ) :
    D.covTIn χ T z = D.covTIn χ T' z := by
  rw [covTIn,covTIn,(region_near h hz).fderivWithin_eq (h hz),h hz]

variable [IsManifold 𝓘(ℝ,E) ∞ M] (D : NormalSlab J E M)

include D in
/-- The differential of a function in any product chart. -/
theorem diff_chart {f : ℝ × M → F} (hf : SmoothFunction J E f) (hχ : χ ∈ maximalAtlas 𝓢 ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (X : ℝ × E) :
    diff J f p X = fderivWithin ℝ (coord χ f) (side J.carrier E) (coords χ p) (frame χ p X) := by
  have hρ := preferred_atlas (E := E) p
  have hy := preferred_source (E := E) p
  have ht := D.transition (Θ := ℝ) hρ hχ isOpen_univ
  have hz : coords (preferred p) p ∈ side J.carrier E ∩
      univ ×ˢ ((preferred p).target ∩ (preferred p).symm ⁻¹' χ.source) :=
    ⟨⟨hp,mem_univ _⟩,mem_univ _,Slab.overlap hy hx⟩
  have h := ht.D_eq (f := fun q => coord (preferred p) f q.1) (f' := fun q => coord χ f q.1)
    (.lift (hf χ hχ)) hz (mem_univ (0:ℝ)) fun w hw => coord_change f hw.2.2.2
  have hc : change (preferred p) χ (coords (preferred p) p) = coords χ p :=
    Slab.change_at hy p.1 χ
  have h' := congrArg (fun B : (ℝ × E) →L[ℝ] F => B (frame (preferred p) p X)) h
  change fderivWithin ℝ (coord (preferred p) f) (side J.carrier E) (coords (preferred p) p)
    (frame (preferred p) p X) = fderivWithin ℝ (coord χ f) (side J.carrier E)
      (change (preferred p) χ (coords (preferred p) p))
        (fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p)
          (frame (preferred p) p X)) at h'
  rw [hc,transition_frame hρ hχ hp hy hx,frame_preferred] at h'
  exact h'

/-- The covariant derivative of a vector field in any product chart. -/
theorem cov_chart {Y : ℝ × M → ℝ × E} (hY : SmoothVector J Y) (hχ : χ ∈ maximalAtlas 𝓢 ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (X : ℝ × E) :
    frame χ p (D.cov p Y X) = D.covIn χ (rep χ Y) (coords χ p) (frame χ p X) := by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  have hρ := preferred_atlas (E := E) p
  have hy := preferred_source (E := E) p
  have ht := D.transition (Θ := ℝ) hρ hχ isOpen_univ
  have hz : coords (preferred p) p ∈ side J.carrier E ∩
      univ ×ˢ ((preferred p).target ∩ (preferred p).symm ⁻¹' χ.source) :=
    ⟨⟨hp,mem_univ _⟩,mem_univ _,Slab.overlap hy hx⟩
  have h := ht.cov_eq (Y := fun q => rep (preferred p) Y q.1) (Y' := fun q => rep χ Y q.1)
    (.lift (hY _ hρ)) (.lift (hY χ hχ)) hz (mem_univ (0:ℝ)) (fun w hw => by
      change fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) w
        (rep (preferred p) Y w) = rep χ Y (change (preferred p) χ w)
      rw [rep,unframe hρ hχ hw,rep,change_coords hw.2.2.2]) (frame (preferred p) p X)
  have hc : change (preferred p) χ (coords (preferred p) p) = coords χ p :=
    Slab.change_at hy p.1 χ
  change fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p)
    (D.covIn (preferred p) (rep (preferred p) Y) (coords (preferred p) p)
      (frame (preferred p) p X)) = D.covIn χ (rep χ Y)
        (change (preferred p) χ (coords (preferred p) p))
        (fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p)
          (frame (preferred p) p X)) at h
  rw [hc,transition_frame hρ hχ hp hy hx,frame_preferred] at h
  rw [← h]
  have h₂ := transition_frame (χ := preferred p) (ξ := χ) hρ hχ hp hy hx (D.cov p Y X)
  rw [frame_preferred] at h₂
  exact h₂.symm

/-- The covariant derivative of a tensor field in any product chart. -/
theorem covT_chart {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T)
    (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (X : ℝ × E)
    (m : Fin r → ℝ × E) : D.covT p T X m =
      D.covTIn χ (repT χ T) (coords χ p) (frame χ p X) (fun i => frame χ p (m i)) := by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  have hρ := preferred_atlas (E := E) p
  have hy := preferred_source (E := E) p
  have ht := D.transition (Θ := ℝ) hρ hχ isOpen_univ
  have hz : coords (preferred p) p ∈ side J.carrier E ∩
      univ ×ˢ ((preferred p).target ∩ (preferred p).symm ⁻¹' χ.source) :=
    ⟨⟨hp,mem_univ _⟩,mem_univ _,Slab.overlap hy hx⟩
  have h := ht.covT_eq (T := fun q => repT (preferred p) T q.1) (T' := fun q => repT χ T q.1)
    (.lift (hT _ hρ)) (.lift (hT χ hχ)) hz (mem_univ (0:ℝ)) (fun w hw => by
      change repT (preferred p) T w = pull (fderivWithin ℝ (change (preferred p) χ)
        (side J.carrier E) w) (repT χ T (change (preferred p) χ w))
      have hs : (w.1,(preferred p).symm w.2).2 ∈ (preferred p).source :=
        (preferred p).map_target hw.2.2.1
      have hs' : (w.1,(preferred p).symm w.2).2 ∈ χ.source := hw.2.2.2
      ext m
      rw [repT,repT,change_coords hw.2.2.2]
      simp only [pull_apply]
      refine congrArg _ (funext fun i => ?_)
      obtain ⟨Y,hY⟩ : ∃ Y, frame (preferred p) (w.1,(preferred p).symm w.2) Y = m i :=
        ⟨_,frame_inverse hρ hs _⟩
      rw [← hY,unframe hρ hχ hw,inverse_frame hρ hs,inverse_frame hχ hs'])
      (frame (preferred p) p X)
  have hc : change (preferred p) χ (coords (preferred p) p) = coords χ p :=
    Slab.change_at hy p.1 χ
  have h' := congrArg (fun B : (ℝ × E) [×r]→L[ℝ] ℝ =>
    B (fun i => frame (preferred p) p (m i))) h
  change D.covTIn (preferred p) (repT (preferred p) T) (coords (preferred p) p)
    (frame (preferred p) p X) (fun i => frame (preferred p) p (m i)) =
      D.covTIn χ (repT χ T) (change (preferred p) χ (coords (preferred p) p))
        (fderivWithin ℝ (change (preferred p) χ) (side J.carrier E) (coords (preferred p) p)
          (frame (preferred p) p X))
        (fun i => fderivWithin ℝ (change (preferred p) χ) (side J.carrier E)
          (coords (preferred p) p) (frame (preferred p) p (m i))) at h'
  have hd (Y : ℝ × E) : fderivWithin ℝ (change (preferred p) χ) (side J.carrier E)
      (coords (preferred p) p) Y = frame χ p Y := by
    have hY := transition_frame hρ hχ hp hy hx Y
    rwa [frame_preferred] at hY
  rw [hc] at h'
  simp only [frame_preferred,hd] at h'
  exact h'

end Curvature.Optical.AngularGeometry.NormalSlab
