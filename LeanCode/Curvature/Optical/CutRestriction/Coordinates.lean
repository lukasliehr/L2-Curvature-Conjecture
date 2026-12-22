import Curvature.Optical.CutRestriction.Patch

/-!
# Simultaneous time and phase coordinates

The inverse in `st:ff098-1:restriction` is an actual smooth inverse
between open subsets of the ambient spaces. The fixed time coordinate
ensures that it restricts to either side of any included cap.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open NormalFoliation CutAmbient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C : CutLevel E M} {t v : ℝ} {D : Box E} {A : C.ChartAt}
    {x : E} {z : ℝ × E}

abbrev Labels := ℝ × ℝ × Plane

def labels (C : CutLevel E M) (D : Box E) (z : ℝ × E) : Labels :=
  (z.1,-D.U z,C.free z)

theorem labels_smooth (C : CutLevel E M) (D : Box E) :
    ContDiffOn ℝ ∞ (C.labels D) D.W :=
  contDiffOn_fst.prodMk (D.smooth.neg.prodMk C.free_smooth.contDiffOn)

theorem labels_deriv (C : CutLevel E M) (hz : z ∈ D.W) (u : ℝ × E) :
    fderiv ℝ (C.labels D) z u = (u.1,-fderiv ℝ D.U z u,C.free u) := by
  let L : (ℝ × E) →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).comp
      (C.split.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E))
  have hd := ((D.smooth.contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (C.labels D) ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((-fderiv ℝ D.U z).prod L)) z :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.prodMk (hd.neg.prodMk L.hasFDerivAt)
  rw [he.fderiv]
  rfl

structure Coordinates (C : CutLevel E M) (D : Box E) where
  chart : OpenPartialHomeomorph (ℝ × E) Labels
  formula : ⇑chart = C.labels D
  sub : chart.source ⊆ D.W
  smooth : ContDiffOn ℝ ∞ chart chart.source
  inverse : ContDiffOn ℝ ∞ chart.symm chart.target

namespace Patch

variable (H : C.Patch t A D)
include H

theorem on_slice (hx : x ∈ D.Y) : C.labels D (t,x) = (t,C.split x) := by
  rw [labels,H.phase x hx]
  rfl

theorem spatial_derivative (hx : x ∈ D.Y) (w : E) :
    fderiv ℝ (C.labels D) (t,x) (space w) = (0,C.split w) := by
  have hz : (t,x) ∈ D.W := ⟨H.time,hx⟩
  have hd := ((C.labels_smooth D).contDiffAt (D.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he : slice (C.labels D) t =ᶠ[𝓝 x] fun y => (t,C.split y) :=
    (D.open_space.eventually_mem hx).mono (fun _ hy => H.on_slice hy)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [slice_derivative hd] at h
  exact DFunLike.congr_fun (h.trans ((hasFDerivAt_const t x).prodMk
    C.split.toContinuousLinearMap.hasFDerivAt).fderiv) w

theorem injective (hx : x ∈ D.Y) :
    Function.Injective (fderiv ℝ (C.labels D) (t,x)) := by
  intro u w he
  have h : fderiv ℝ (C.labels D) (t,x) (u-w) = 0 := by rw [map_sub,he,sub_self]
  have h₀ : (u-w).1 = 0 := by
    rw [C.labels_deriv (show (t,x) ∈ D.W from ⟨H.time,hx⟩)] at h
    exact congrArg Prod.fst h
  have h₂ : (u-w).2 = 0 := by
    rw [show u-w = space (u-w).2 from Prod.ext h₀ rfl,H.spatial_derivative hx] at h
    exact (map_eq_zero_iff C.split C.split.injective).mp (congrArg Prod.snd h)
  exact sub_eq_zero.mp (Prod.ext h₀ h₂)

/-- Time-preserving inversion. At the base slice the spatial differential
is the original linear splitting, with no error term. -/
theorem coordinates (hx : x ∈ D.Y) :
    ∃ B : C.Coordinates D, (t,x) ∈ B.chart.source := by
  have hr : finrank ℝ (ℝ × E) = finrank ℝ Labels := by
    rw [finrank_prod,finrank_prod,← C.split.toLinearEquiv.finrank_eq]
  let L := LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ (C.labels D) (t,x)).toLinearMap (H.injective hx) hr
  obtain ⟨φ,he,hp,hs,hf,hi⟩ := smoothLocalInverse_of_linearEquiv D.isOpen
    (show (t,x) ∈ D.W from ⟨H.time,hx⟩) (C.labels_smooth D) (by simp) (L := L) rfl
  exact ⟨⟨φ,he,hs,hf,hi⟩,hp⟩

end Patch

namespace Coordinates

variable (B : C.Coordinates D)

theorem apply (z : ℝ × E) : B.chart z = (z.1,-D.U z,C.free z) :=
  congrFun B.formula z

theorem inverse_time {w : Labels} (hw : w ∈ B.chart.target) :
    (B.chart.symm w).1 = w.1 :=
  (congrArg Prod.fst (B.apply _)).symm.trans (congrArg Prod.fst (B.chart.right_inv hw))

theorem restrict (J : Set ℝ) :
    InvOn B.chart.symm B.chart (B.chart.source ∩ (J ×ˢ univ))
      (B.chart.target ∩ (J ×ˢ univ)) ∧
    MapsTo B.chart (B.chart.source ∩ (J ×ˢ univ)) (B.chart.target ∩ (J ×ˢ univ)) ∧
    MapsTo B.chart.symm (B.chart.target ∩ (J ×ˢ univ)) (B.chart.source ∩ (J ×ˢ univ)) := by
  refine ⟨⟨fun _ h => B.chart.left_inv h.1,fun _ h => B.chart.right_inv h.1⟩,?_,?_⟩
  · intro z hz
    exact ⟨B.chart.map_source hz.1,by rw [B.apply]; exact ⟨hz.2.1,mem_univ _⟩⟩
  · intro w hw
    exact ⟨B.chart.map_target hw.1,(B.inverse_time hw.1).symm ▸ hw.2.1,mem_univ _⟩

end Coordinates
end Curvature.Optical.CutLevel
