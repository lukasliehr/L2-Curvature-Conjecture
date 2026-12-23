import Curvature.Einstein.Calculus
import Curvature.Optical.NormalData.Comparison
import Curvature.Optical.NormalData.Levels
import Curvature.Optical.NormalizedPhase.SliceTransport

/-!
# Boundary charts from the product chart

For `st:fd031-1:phase-levels`. A local extension of `(t,x) ↦ (t,Ψ_t(x))` across a cap has a
block-triangular invertible differential. Its local inverse preserves time, so it is a boundary
chart of each level through the point, in which the level is flat.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

namespace SliceDiffeo
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : Set ℝ} {Φ : ℝ × E → F} {Θ : ℝ × F → E} (h : SliceDiffeo I Φ Θ)
    {z : ℝ × E}
include h

/-- The differential of a slice of a diffeomorphism of the slab is invertible. -/
theorem slice_equiv (hz : z.1 ∈ I) :
    ∃ L : E ≃L[ℝ] F, HasFDerivAt (fun x => Φ (z.1,x)) (L : E →L[ℝ] F) z.2 := by
  obtain ⟨d,hd,-⟩ := h.slice hz
  have he : ⇑d = fun x => Φ (z.1,x) := funext hd
  refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ d z.2) (fderiv ℝ d.symm (d z.2))
    (NormalData.inverse_differential d z.2) fun v => ?_,?_⟩
  · have hh := NormalData.inverse_differential d.symm (d z.2) v
    rwa [d.symm_apply_apply] at hh
  · rw [← he]
    exact ((d.contDiff.differentiable (by simp)) z.2).hasFDerivAt

/-- A nonzero linear function of the slice chart has a nonzero differential. -/
theorem scalar_differential_ne (hz : z.1 ∈ I) {l : F →L[ℝ] ℝ} (hl : l ≠ 0) :
    fderiv ℝ (fun x => l (Φ (z.1,x))) z.2 ≠ 0 := by
  obtain ⟨L,hL⟩ := h.slice_equiv hz
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hl
  have hd : HasFDerivAt (fun x => l (Φ (z.1,x))) (l.comp (L : E →L[ℝ] F)) z.2 :=
    l.hasFDerivAt.comp z.2 hL
  rw [hd.fderiv]
  intro h₀
  have h₁ := DFunLike.congr_fun h₀ (L.symm v)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] at h₁
  exact hv h₁

/-- Near every point of the slab, including the caps, the diffeomorphism is the restriction of a
time-preserving smooth chart of the ambient space. -/
theorem ambient_chart [FiniteDimensional ℝ E] (hz : z.1 ∈ I) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × F), z ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ (∀ p, (e p).1 = p.1) ∧
      ∀ p ∈ e.source, p.1 ∈ I → (e p).2 = Φ p := by
  obtain ⟨L,hL⟩ := h.slice_equiv hz
  obtain ⟨U,g,ho,hzU,hg,he⟩ := (h.smooth z ⟨hz,mem_univ _⟩).open_extension
  have hd : HasFDerivAt (fun x => L.symm (g (z.1,x))) (ContinuousLinearMap.id ℝ E) z.2 := by
    have hh : (fun x => g (z.1,x)) =ᶠ[𝓝 z.2] fun x => Φ (z.1,x) := by
      have hU : ∀ᶠ x in 𝓝 z.2, (z.1,x) ∈ U :=
        (Continuous.prodMk_right z.1).continuousAt.eventually (ho.mem_nhds hzU)
      filter_upwards [hU] with x hx using he ⟨⟨hz,mem_univ _⟩,hx⟩
    have h₁ := (L.symm : F →L[ℝ] E).hasFDerivAt.comp z.2 (hL.congr_of_eventuallyEq hh)
    exact h₁.congr_fderiv (ContinuousLinearMap.ext fun v => L.symm_apply_apply v)
  obtain ⟨e,hf,hm,hs,h₁,h₂,-⟩ := Einstein.augmented_inverse (y := fun p => L.symm (g p))
    (k := ∞) ho hzU (L.symm.contDiff.comp_contDiffOn hg) (by simp)
    (by rw [hd.fderiv]; exact Function.injective_id)
  let A : (ℝ × E) ≃L[ℝ] (ℝ × F) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L
  have hc : ∀ p, A (e p) = (p.1,g p) := by
    intro p
    rw [hf]
    exact Prod.ext rfl (L.apply_symm_apply (g p))
  refine ⟨e.transHomeomorph A.toHomeomorph,hm,A.contDiff.comp_contDiffOn h₁,
    h₂.comp A.symm.contDiff.contDiffOn fun _ hp => hp,fun p => congrArg Prod.fst (hc p),
    fun p hp ht => ?_⟩
  change (A (e p)).2 = _
  rw [hc]
  exact he ⟨⟨ht,mem_univ _⟩,hs hp⟩

end SliceDiffeo

namespace NormalData
open Angular (Sphere Space)

variable {I : Set ℝ} {u : Family} {w : Sphere} {Θ : ℝ × PhaseSpace w → Space} {z : Event}

/-- The spatial differential of the phase does not vanish where the slice chart is regular. -/
theorem slice_differential_ne (h : SliceDiffeo I (fun p : Event => Ψ u p.1 w p.2) Θ)
    (hz : z.1 ∈ I) : Dx (slice u z.1) w z.2 ≠ 0 := by
  refine h.scalar_differential_ne (l := WithLp.fstL 2 ℝ ℝ (Angular.planeAt w →L[ℝ] ℝ)) hz ?_
  exact DFunLike.ne_iff.mpr ⟨WithLp.toLp 2 (1,0),one_ne_zero⟩

/-- The product chart gives a time-preserving boundary chart of every level at every point of
the slab. On the slab its second component is `Ψ`. -/
theorem exists_levelChart (h : SliceDiffeo I (fun p : Event => Ψ u p.1 w p.2) Θ) (hz : z.1 ∈ I)
    (s : ℝ) : ∃ e : LevelChart I u w s z, (∀ p, (e.chart p).1 = p.1) ∧
      ∀ p ∈ e.chart.source, p.1 ∈ I → (e.chart p).2 = Ψ u p.1 w p.2 := by
  obtain ⟨e,hm,h₁,h₂,ht,he⟩ := h.ambient_chart hz
  refine ⟨⟨e,hm,h₁,h₂,fun p _ => by rw [ht p],fun p hp hI => ?_⟩,ht,he⟩
  rw [he p hp hI]
  exact and_iff_right hI

end NormalData
end Curvature.Optical
