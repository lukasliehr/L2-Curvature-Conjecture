import Curvature.Optical.AngularGeometry.Tensor

/-!
# Changes of coordinates between two charts of one metric

For the derived fields of `st:fm114-1:geometry`. A coordinate change is smooth within the slab
and preserves the metric, so the Koszul formula gives the transformation law of the connection
coefficients also at an included cap. Differentials, covariant derivatives of vector fields and
covariant derivatives of tensors of every rank are therefore independent of the chart.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open Function (update)

variable {V Θ F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map φ on the open set W, carrying the metric of the chart P to the metric of the chart Q. -/
structure Change (P Q : LocalMetric V Θ) (φ : V → V) (W : Set V) : Prop where
  isOpen : IsOpen W
  sub : W ⊆ P.U
  smooth : ContDiffOn ℝ ∞ φ (P.S ∩ W)
  slab : MapsTo φ P.S Q.S
  maps : MapsTo φ (P.S ∩ W) Q.toPatch.K
  angles : P.Ξ = Q.Ξ
  invertible : ∀ z ∈ P.S ∩ W, (fderivWithin ℝ φ P.S z).IsInvertible
  metric : ∀ z ∈ P.S ∩ W, ∀ X Y, P.g z X Y =
    Q.g (φ z) (fderivWithin ℝ φ P.S z X) (fderivWithin ℝ φ P.S z Y)

namespace Change

variable {P Q : LocalMetric V Θ} {φ : V → V} {W : Set V}

/-- The part of the first chart in which the change is defined. -/
private def on (h : Change P Q φ W) : Patch V Θ := { P.toPatch with U := W, openU := h.isOpen }

variable (h : Change P Q φ W) {z : V} {s : Θ}
include h

private theorem mem_on (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ) : (z,s) ∈ h.on.R := ⟨hz,hs⟩

theorem mem_source (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ) : (z,s) ∈ P.R := ⟨⟨hz.1,h.sub hz.2⟩,hs⟩

theorem mem_target (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ) : (φ z,s) ∈ Q.R := ⟨h.maps hz,h.angles ▸ hs⟩

theorem has (hz : z ∈ P.S ∩ W) : HasFDerivWithinAt φ (fderivWithin ℝ φ P.S z) P.S z := by
  have hd := (h.smooth.differentiableOn (by simp) z hz).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin P.S (h.isOpen.mem_nhds hz.2))
  exact hd.hasFDerivWithinAt

/-- The chain rule within the slab. -/
theorem D_eq {f f' : V × Θ → F} (hf : Q.Smooth f') (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ)
    (he : ∀ w ∈ P.S ∩ W, f (w,s) = f' (φ w,s)) :
    P.D f (z,s) = (Q.D f' (φ z,s)).comp (fderivWithin ℝ φ P.S z) := by
  have hc := (Patch.Smooth.hasD hf (h.mem_target hz hs)).comp z (h.has hz) h.slab
  refine (hc.congr_of_eventuallyEq ?_ (he z hz)).fderivWithin (P.unique _ hz.1)
  filter_upwards [inter_mem_nhdsWithin P.S (h.isOpen.mem_nhds hz.2)] with w hw using he w hw

private theorem smooth_map : h.on.Smooth (fun q : V × Θ => φ q.1) :=
  .lift h.smooth

/-- The transformation law of the connection coefficients. -/
theorem Γ_eq [CompleteSpace V] (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ) (X Y : V) :
    fderivWithin ℝ φ P.S z (P.Γ z X Y) =
      Q.Γ (φ z) (fderivWithin ℝ φ P.S z X) (fderivWithin ℝ φ P.S z Y) +
        fderivWithin ℝ (fderivWithin ℝ φ P.S) P.S z X Y := by
  let A := fderivWithin ℝ φ P.S
  let A₂ := fderivWithin ℝ A P.S z
  have hq := h.mem_on hz hs
  have hA : h.on.Smooth (fun q : V × Θ => A q.1) := h.smooth_map.D
  have hG : h.on.Smooth (fun q : V × Θ => Q.g (φ q.1)) :=
    Q.smooth_g.comp h.smooth_map fun w hw => h.maps hw.1
  have hc (X' : V) : h.on.D (fun q : V × Θ => Q.g (φ q.1)) (z,s) X' =
      fderivWithin ℝ Q.g Q.S (φ z) (A z X') := by
    have hd := (Patch.Smooth.hasD Q.smooth_metric (h.mem_target hz hs)).comp z (h.has hz) h.slab
    exact congrArg (fun B : V →L[ℝ] Form V => B X') (hd.fderivWithin (P.unique _ hz.1))
  have hd (X Y Z : V) : fderivWithin ℝ P.g P.S z X Y Z =
      fderivWithin ℝ Q.g Q.S (φ z) (A z X) (A z Y) (A z Z) +
        Q.g (φ z) (A₂ X Y) (A z Z) + Q.g (φ z) (A z Y) (A₂ X Z) := by
    have h₁ := Patch.D_apply₂ hG (hA.at Y) (hA.at Z) hq X
    have h₂ : h.on.D (fun q : V × Θ => P.g q.1 Y Z) (z,s) X = fderivWithin ℝ P.g P.S z X Y Z := by
      have hg : h.on.Smooth (fun q : V × Θ => P.g q.1) :=
        .lift (P.smooth_g.mono (inter_subset_inter_right _ h.sub))
      rw [Patch.D_at (hg.at Y) hq,Patch.D_at hg hq]
      rfl
    have h₃ : h.on.D (fun q : V × Θ => P.g q.1 Y Z) (z,s) =
        h.on.D (fun q : V × Θ => Q.g (φ q.1) (A q.1 Y) (A q.1 Z)) (z,s) :=
      Patch.D_congr (fun w hw => h.metric _ hw.1 Y Z) hq
    rw [← h₂,h₃,h₁,hc,Patch.D_at hA hq,Patch.D_at hA hq]
    rfl
  have hsymm (X Y : V) : A₂ X Y = A₂ Y X := h.smooth_map.second_symm hq X Y
  have hqs := h.mem_source hz hs
  have hqt := h.mem_target hz hs
  refine LocalMetric.injective (P := Q) hqt fun Z' => ?_
  obtain ⟨e,he⟩ := h.invertible z hz
  obtain ⟨Z,rfl⟩ : ∃ Z, A z Z = Z' := ⟨e.symm Z',by
    change fderivWithin ℝ φ P.S z _ = _
    rw [← he]
    exact e.apply_symm_apply Z'⟩
  have hl := LocalMetric.lower_eq (P := P) hqs X Y Z
  have hr := LocalMetric.lower_eq (P := Q) hqt (A z X) (A z Y) (A z Z)
  have hm := h.metric z hz (P.Γ z X Y) Z
  have hs' := Q.symm _ (h.maps hz)
  change Q.g (φ z) (A z (P.Γ z X Y)) (A z Z) =
    Q.g (φ z) (Q.Γ (φ z) (A z X) (A z Y) + A₂ X Y) (A z Z)
  rw [map_add,add_apply]
  change P.g z (P.Γ z X Y) Z = Q.g (φ z) (A z (P.Γ z X Y)) (A z Z) at hm
  change P.g z (P.Γ z X Y) Z = _ at hl
  change Q.g (φ z) (Q.Γ (φ z) (A z X) (A z Y)) (A z Z) = _ at hr
  rw [← hm,hl,hr,hd X Y Z,hd Y X Z,hd Z X Y,hsymm Y X,hsymm Z X,hsymm Z Y,
    hs' (A₂ X Z) (A z Y)]
  ring

/-- The covariant derivative of a vector field does not depend on the chart. -/
theorem cov_eq [CompleteSpace V] {Y Y' : V × Θ → V} (hY : P.Smooth Y) (hY' : Q.Smooth Y')
    (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ)
    (he : ∀ w ∈ P.S ∩ W, fderivWithin ℝ φ P.S w (Y (w,s)) = Y' (φ w,s)) (X : V) :
    fderivWithin ℝ φ P.S z (P.cov Y (z,s) X) =
      Q.cov Y' (φ z,s) (fderivWithin ℝ φ P.S z X) := by
  have hq := h.mem_on hz hs
  have hA : h.on.Smooth (fun q : V × Θ => fderivWithin ℝ φ P.S q.1) := h.smooth_map.D
  have hYo : h.on.Smooth Y := hY.mono (prod_mono (inter_subset_inter_right _ h.sub) Subset.rfl)
  have h₁ := Patch.D_apply hA hYo hq X
  have h₂ := h.D_eq (f := fun q => fderivWithin ℝ φ P.S q.1 (Y q)) hY' hz hs he
  have h₃ := congrArg (fun B : V →L[ℝ] V => B X) h₂
  change P.D (fun q => fderivWithin ℝ φ P.S q.1 (Y q)) (z,s) X =
    Q.D Y' (φ z,s) (fderivWithin ℝ φ P.S z X) at h₃
  change P.D (fun q => fderivWithin ℝ φ P.S q.1 (Y q)) (z,s) X =
    fderivWithin ℝ (fderivWithin ℝ φ P.S) P.S z X (Y (z,s)) +
      fderivWithin ℝ φ P.S z (P.D Y (z,s) X) at h₁
  rw [LocalMetric.cov_apply,LocalMetric.cov_apply,map_add,h.Γ_eq hz hs,he z hz,← h₃,h₁]
  abel

/-- The covariant derivative of a tensor does not depend on the chart. -/
theorem covT_eq [CompleteSpace V] {r : ℕ} {T T' : V × Θ → V [×r]→L[ℝ] ℝ} (hT : P.Smooth T)
    (hT' : Q.Smooth T') (hz : z ∈ P.S ∩ W) (hs : s ∈ P.Ξ)
    (he : ∀ w ∈ P.S ∩ W, T (w,s) = pull (fderivWithin ℝ φ P.S w) (T' (φ w,s))) (X : V) :
    P.covT T (z,s) X = pull (fderivWithin ℝ φ P.S z)
      (Q.covT T' (φ z,s) (fderivWithin ℝ φ P.S z X)) := by
  have hq := h.mem_on hz hs
  have hA : h.on.Smooth (fun q : V × Θ => fderivWithin ℝ φ P.S q.1) := h.smooth_map.D
  have hTo : h.on.Smooth T := hT.mono (prod_mono (inter_subset_inter_right _ h.sub) Subset.rfl)
  have hφ : h.on.Smooth (fun q : V × Θ => T' (φ q.1,q.2)) :=
    ContDiffOn.comp hT' (h.smooth_map.prodMk contDiffOn_snd) fun w hw => h.mem_target hw.1 hw.2
  ext m
  have h₁ := Patch.D_eval_const hTo hq X m
  have h₂ := Patch.D_eval hφ (fun i => hA.at (m i)) hq X
  have h₃ : h.on.D (fun q => T q m) (z,s) = h.on.D (fun q : V × Θ => T' (φ q.1,q.2)
      (fun i => fderivWithin ℝ φ P.S q.1 (m i))) (z,s) := by
    have hh : (fun w => T (w,s) m) =ᶠ[𝓝[P.S] z] fun w => T' (φ w,s)
        (fun i => fderivWithin ℝ φ P.S w (m i)) := by
      filter_upwards [inter_mem_nhdsWithin P.S (h.isOpen.mem_nhds hz.2)] with w hw
      rw [he w hw]
      rfl
    exact hh.fderivWithin_eq (by rw [he z hz]; rfl)
  have h₄ : h.on.D (fun q : V × Θ => T' (φ q.1,q.2)) (z,s) X =
      Q.D T' (φ z,s) (fderivWithin ℝ φ P.S z X) :=
    congrArg (fun B : V →L[ℝ] V [×r]→L[ℝ] ℝ => B X)
      (h.D_eq (f := fun q => T' (φ q.1,q.2)) hT' hz hs fun _ _ => rfl)
  have h₅ (i : Fin r) : h.on.D (fun q : V × Θ => fderivWithin ℝ φ P.S q.1 (m i)) (z,s) X =
      fderivWithin ℝ (fderivWithin ℝ φ P.S) P.S z X (m i) := by
    rw [Patch.D_at hA hq]
    rfl
  rw [LocalMetric.covT_apply,pull_apply,LocalMetric.covT_apply]
  change h.on.D T (z,s) X m - _ = _
  rw [← h₁,h₃,h₂,h₄]
  have hsum : ∑ i, T (z,s) (update m i (P.Γ z X (m i))) =
      ∑ i, T' (φ z,s) (update (fun j => fderivWithin ℝ φ P.S z (m j)) i
        (Q.Γ (φ z) (fderivWithin ℝ φ P.S z X) (fderivWithin ℝ φ P.S z (m i)))) +
      ∑ i, T' (φ z,s) (update (fun j => fderivWithin ℝ φ P.S z (m j)) i
        (fderivWithin ℝ (fderivWithin ℝ φ P.S) P.S z X (m i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he z hz,pull_apply,← ContinuousMultilinearMap.map_update_add,← h.Γ_eq hz hs]
    refine congrArg _ (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [h₅]
  rw [hsum]
  ring

end Change
end Curvature.Optical.AngularGeometry
