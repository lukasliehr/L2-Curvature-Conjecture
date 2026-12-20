import Curvature.Extension.Classical.Residual.Linear

/-!
# Smooth maps with simultaneous derivative bounds on an open ball

The finite contractions in the constraint residual use linear maps,
bounded bilinear maps, sums, and the smooth inverse correction. Every
intermediate expression represented here vanishes at zero.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Calculus

variable {E F G D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {τ : ℝ} {f g : E → F} {u : E → G}

structure Regular (τ : ℝ) (f : E → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball 0 τ)
  jets : BoundedJets f (ball 0 τ)
  zero : f 0 = 0

namespace Regular

theorem bounded (hf : Regular τ f) : Bornology.IsBounded (f '' ball 0 τ) := by
  obtain ⟨C, hC⟩ := hf.jets
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa only [norm_iteratedFDeriv_zero] using hC 0 x hx

theorem norm_le (hf : Regular τ f) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E) τ, ‖f x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := hf.jets
  have hd (x : E) (hx : x ∈ ball 0 τ) : ‖fderiv ℝ f x‖ ≤ C 1 := by
    rw [← norm_iteratedFDeriv_one]
    exact hC 1 x hx
  refine ⟨C 1, (norm_nonneg _).trans (hd _ (mem_ball_self hτ)), fun x hx => ?_⟩
  have h := (convex_ball (0 : E) τ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)) hd (mem_ball_self hτ) hx
  rwa [hf.zero, sub_zero, sub_zero] at h

theorem linear (τ : ℝ) (L : E →L[ℝ] F) : Regular τ L :=
  ⟨L.contDiff.contDiffOn, BoundedJets.linear isBounded_ball L, map_zero L⟩

theorem map (L : F →L[ℝ] G) (hf : Regular τ f) : Regular τ (fun x => L (f x)) := by
  obtain ⟨hs, hj⟩ := BoundedJets.comp isOpen_ball isOpen_univ (subset_refl _)
    L.contDiff.contDiffOn hf.smooth (mapsTo_univ _ _) (BoundedJets.linear hf.bounded L) hf.jets
  exact ⟨hs, hj, by rw [hf.zero, map_zero]⟩

theorem bilinear (L : F →L[ℝ] G →L[ℝ] D) (hf : Regular τ f) (hu : Regular τ u) :
    Regular τ (fun x => L (f x) (u x)) := by
  have h := hf.map L
  exact ⟨h.smooth.clm_apply hu.smooth,
    BoundedJets.clm_apply isOpen_ball (subset_refl _) h.smooth hu.smooth h.jets hu.jets,
    by rw [hu.zero, map_zero]⟩

theorem add (hf : Regular τ f) (hg : Regular τ g) : Regular τ (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth,
    BoundedJets.add isOpen_ball (subset_refl _) hf.smooth hg.smooth hf.jets hg.jets,
    by rw [hf.zero, hg.zero, add_zero]⟩

theorem neg (hf : Regular τ f) : Regular τ (fun x => -f x) :=
  hf.map (-ContinuousLinearMap.id ℝ F)

theorem sub (hf : Regular τ f) (hg : Regular τ g) : Regular τ (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (r : ℝ) (hf : Regular τ f) : Regular τ (fun x => r • f x) :=
  hf.map (r • ContinuousLinearMap.id ℝ F)

theorem sum {ι : Type*} [Fintype ι] (v : ι → E → F) (hv : ∀ i, Regular τ (v i)) :
    Regular τ (fun x => ∑ i, v i x) := by
  obtain ⟨ha, hb⟩ := BoundedJets.sum Finset.univ v isOpen_ball (subset_refl _)
    (fun i _ => (hv i).smooth) (fun i _ => (hv i).jets)
  rw [show (fun x => ∑ i, v i x) = ∑ i, v i from funext fun _ => (Finset.sum_apply ..).symm]
  exact ⟨ha, hb, by simp only [Finset.sum_apply, fun i => (hv i).zero, Finset.sum_const_zero]⟩

theorem pair (hf : Regular τ f) (hu : Regular τ u) :
    Regular τ (fun x => WithLp.toLp 2 (f x, u x)) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.toContinuousLinearMap
  have h₁ := hf.map (e.comp (ContinuousLinearMap.inl ℝ F G))
  have h₂ := hu.map (e.comp (ContinuousLinearMap.inr ℝ F G))
  have he (x : E) : WithLp.toLp 2 (f x, u x) =
      (e.comp (ContinuousLinearMap.inl ℝ F G)) (f x) +
        (e.comp (ContinuousLinearMap.inr ℝ F G)) (u x) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    change _ = e ((f x, 0) + (0, u x))
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  simp_rw [he]
  exact h₁.add h₂

theorem comp {v : F → G} (hv : Regular τ v) (hf : Regular τ f)
    (hm : MapsTo f (ball 0 τ) (ball 0 τ)) : Regular τ (fun x => v (f x)) := by
  obtain ⟨C, hC⟩ := hv.jets
  obtain ⟨hs, hj⟩ := BoundedJets.comp isOpen_ball isOpen_ball (subset_refl _)
    hv.smooth hf.smooth hm ⟨C, fun n x hx => hC n x (hm.image_subset hx)⟩ hf.jets
  exact ⟨hs, hj, by rw [hf.zero, hv.zero]⟩

end Regular
end Curvature.Extension.Classical.Residual
