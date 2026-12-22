import Curvature.Optical.CutRestriction.Coordinates

/-!
# Screen directions and extension of tangent fields

In simultaneous coordinates the two free fields are the derivatives
of the inverse coordinate map. They span precisely the common kernel
of the phase and time differentials. Extending the two components of a
cut field constantly in the labels therefore gives a screen extension.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel.Coordinates

open NormalFoliation CutAmbient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C : CutLevel E M} {t v : ℝ} {D : Box E} {A : C.ChartAt}
    {x : E} {z : ℝ × E} (B : C.Coordinates D)

def column : Plane →L[ℝ] Labels :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × Plane)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

def directions (z : ℝ × E) : Plane →L[ℝ] (ℝ × E) :=
  (fderiv ℝ B.chart.symm (B.chart z)).comp column

theorem directions_smooth : ContDiffOn ℝ ∞ B.directions B.chart.source :=
  (((B.inverse.fderiv_of_isOpen B.chart.open_target (m := ∞) (by simp)).comp
    B.smooth (fun _ hz => B.chart.map_source hz))).clm_comp contDiffOn_const

theorem leftD (hz : z ∈ B.chart.source) (w : ℝ × E) :
    fderiv ℝ B.chart.symm (B.chart z) (fderiv ℝ (C.labels D) z w) = w := by
  have he : B.chart.symm ∘ B.chart =ᶠ[𝓝 z] id :=
    (B.chart.open_source.eventually_mem hz).mono (fun _ hy => B.chart.left_inv hy)
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((B.inverse.contDiffAt (B.chart.open_target.mem_nhds
    (B.chart.map_source hz))).differentiableAt (by simp))
    ((B.smooth.contDiffAt (B.chart.open_source.mem_nhds hz)).differentiableAt (by simp)),
    fderiv_id] at he'
  rw [← B.formula]
  exact DFunLike.congr_fun he' w

theorem rightD (hz : z ∈ B.chart.source) (u : Plane) :
    fderiv ℝ (C.labels D) z (B.directions z u) = (0,0,u) := by
  have hw := B.chart.map_source hz
  have he : B.chart ∘ B.chart.symm =ᶠ[𝓝 (B.chart z)] id :=
    (B.chart.open_target.eventually_mem hw).mono (fun _ hy => B.chart.right_inv hy)
  have he' := he.fderiv_eq (𝕜 := ℝ)
  have hd : DifferentiableAt ℝ B.chart (B.chart.symm (B.chart z)) := by
    rw [B.chart.left_inv hz]
    exact (B.smooth.contDiffAt (B.chart.open_source.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_comp _ hd
    ((B.inverse.contDiffAt (B.chart.open_target.mem_nhds hw)).differentiableAt (by simp)),
    B.chart.left_inv hz,fderiv_id] at he'
  rw [← B.formula]
  exact DFunLike.congr_fun he' (column u)

theorem independent (hz : z ∈ B.chart.source) : Function.Injective (B.directions z) := by
  intro u w he
  have h := B.rightD hz u
  rw [he,B.rightD hz w] at h
  exact (congrArg (fun r : Labels => r.2.2) h).symm

theorem directions_iff (hz : z ∈ B.chart.source) (w : ℝ × E) :
    (∃ u, B.directions z u = w) ↔ w.1 = 0 ∧ fderiv ℝ D.U z w = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    have h := B.rightD hz u
    rw [C.labels_deriv (B.sub hz)] at h
    exact ⟨congrArg Prod.fst h,neg_eq_zero.mp (congrArg (fun r : Labels => r.2.1) h)⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨C.free w,?_⟩
    have h := B.leftD hz w
    rw [C.labels_deriv (B.sub hz),h₁,h₂,neg_zero] at h
    exact h

theorem span (hz : z ∈ B.chart.source) (b : Basis (Fin 2) ℝ Plane) (w : ℝ × E) :
    w ∈ Submodule.span ℝ (Set.range fun i => B.directions z (b i)) ↔
      w.1 = 0 ∧ fderiv ℝ D.U z w = 0 := by
  rw [← B.directions_iff hz]
  change w ∈ Submodule.span ℝ (Set.range ((B.directions z).toLinearMap ∘ b)) ↔
    w ∈ LinearMap.range (B.directions z).toLinearMap
  rw [Set.range_comp,← Submodule.map_span (B.directions z).toLinearMap,
    b.span_eq,Submodule.map_top]

theorem on_slice (H : C.Patch t A D) (hx : (t,x) ∈ B.chart.source) (w : Plane) :
    B.directions (t,x) w = C.vertical w := by
  have h := B.leftD hx (C.vertical w)
  rw [show C.vertical w = space (C.split.symm (0,w)) from rfl,
    H.spatial_derivative (B.sub hx).2,C.split.apply_symm_apply] at h
  exact h

def extend (Y : Plane → Plane) (z : ℝ × E) : ℝ × E := B.directions z (Y (C.free z))

theorem extend_smooth {Y : Plane → Plane} {W : Set Plane} (hY : ContDiffOn ℝ ∞ Y W) :
    ContDiffOn ℝ ∞ (B.extend Y) (B.chart.source ∩ C.free ⁻¹' W) :=
  (B.directions_smooth.mono inter_subset_left).clm_apply
    (hY.comp C.free_smooth.contDiffOn inter_subset_right)

theorem extend_tangent (Y : Plane → Plane) (hz : z ∈ B.chart.source) :
    (B.extend Y z).1 = 0 ∧ fderiv ℝ D.U z (B.extend Y z) = 0 :=
  (B.directions_iff hz _).mp ⟨_,rfl⟩

theorem extend_eq (H : C.Patch t A D) (Y : Plane → Plane) {y : Plane}
    (hy : C.insert t v y ∈ B.chart.source) :
    B.extend Y (C.insert t v y) = C.vertical (Y y) := by
  rw [extend,C.free_insert]
  exact B.on_slice H hy _

end Curvature.Optical.CutLevel.Coordinates
