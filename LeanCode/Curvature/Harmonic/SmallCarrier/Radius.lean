import Curvature.Harmonic.SmallCarrier.Distance
import Curvature.Harmonic.Change

/-!
# Equality of harmonic radii after transport

Step 1 of `sc:harmonic:radius-theorem`. The two coordinate matrices
agree on the same open target. This identifies the Hessian norm and
the coordinate Laplacians with their original values, before any
restriction on the size or existence of a harmonic chart.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.SmallCarrier

local notation "I" => 𝓘(ℝ, X)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold I ∞ M] [IsManifold I ∞ N]
    (e : Diffeomorph I I N M ∞) {g : BilinearField I M} (hg : IsRiemannian I g)
    {χ : OpenPartialHomeomorph M X}

omit [IsManifold I ∞ M] in
theorem matrices (g : BilinearField I M) (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ χ.target) :
    metricMatrix (chart e χ) (pull e g) =ᶠ[𝓝 y] metricMatrix χ g := by
  filter_upwards [χ.open_target.mem_nhds hy] with z hz
  rw [metricMatrix,metricMatrix,coefficients e g hχ hz]

omit [IsManifold I ∞ M] in
theorem hessian (g : BilinearField I M) (hχ : χ ∈ maximalAtlas I ∞ M) :
    hessianNorm (chart e χ) (pull e g) = hessianNorm χ g := by
  rw [hessianNorm,hessianNorm,chart_target]
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
  have he (i j a b : Fin 3) :
      Sobolev.directional [Sobolev.axis a,Sobolev.axis b]
        (fun z => metricMatrix (chart e χ) (pull e g) z i j) y =
      Sobolev.directional [Sobolev.axis a,Sobolev.axis b]
        (fun z => metricMatrix χ g z i j) y := by
    refine (Sobolev.directional_congr ?_ _).eq_of_nhds
    filter_upwards [matrices e g hχ hy] with z hz using by rw [hz]
  simp only [hessianSize,he]

theorem coordinate (hχ : χ ∈ maximalAtlas I ∞ M) {x : N} (hx : e x ∈ χ.source) (i : Fin 3) :
    laplacian (riemannian e hg) (fun z => chart e χ z i) x =
      laplacian hg (fun z => χ z i) (e x) := by
  have ha := chart_atlas e hχ
  have h : x ∈ (chart e χ).source := hx
  have he : (fun z => chart e χ z i) ∘ (chart e χ).symm = (fun z => χ z i) ∘ χ.symm := by
    funext y
    simp
  rw [← laplace_chart (riemannian e hg) ha h (chart e χ).open_source (coordinate_smooth ha i) h,
    ← laplace_chart hg hχ hx χ.open_source (coordinate_smooth hχ i) hx,he,chart_apply]
  have hm := matrices e g hχ (χ.map_source hx)
  unfold RicciCoordinates.laplace
  rw [RicciCoordinates.density, RicciCoordinates.density, hm.eq_of_nhds]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  unfold RicciCoordinates.part
  refine congrArg (fun L : X →L[ℝ] ℝ => L _) (EventuallyEq.fderiv_eq ?_)
  filter_upwards [hm] with z hz
  simp only [RicciCoordinates.flux,RicciCoordinates.density,hz]

theorem harmonic_iff (x : N) (r ε : ℝ) (χ : OpenPartialHomeomorph M X) :
    IsHarmonicChart (riemannian e hg) x r ε (chart e χ) ↔
      IsHarmonicChart hg (e x) r ε χ := by
  constructor
  · intro h
    have ha := chart_atlas e.symm h.atlas
    rw [show chart e.symm (chart e χ) = χ from chart_roundtrip e.symm χ] at ha
    have hh := hessian e g ha
    refine ⟨h.positive,h.tolerance,ha,?_,h.centered,?_,?_,hh ▸ h.finite,by rw [← hh]; exact h.bound⟩
    · have hsrc := h.source
      rw [chart_source,ball_eq e hg] at hsrc
      exact preimage_injective.mpr (show Function.Surjective e from e.surjective) hsrc
    · intro i y hy
      obtain ⟨z,rfl⟩ := (show Function.Surjective e from e.surjective) y
      rw [← coordinate e hg ha hy]
      exact h.harmonic _ _ hy
    · intro y hy v
      rw [← coefficients e g ha hy]
      exact h.comparison _ hy v
  · intro h
    have hh := hessian e g h.atlas
    refine ⟨h.positive,h.tolerance,chart_atlas e h.atlas,?_,h.centered,?_,?_,
      hh.trans_lt h.finite,by rw [hh]; exact h.bound⟩
    · rw [chart_source,h.source,ball_eq e hg]
    · intro i y hy
      rw [coordinate e hg h.atlas (x := y) hy]
      exact h.harmonic _ _ hy
    · intro y hy v
      rw [coefficients e g h.atlas hy]
      exact h.comparison _ hy v

theorem radius_eq (x : N) (ε : ℝ) :
    radius (riemannian e hg) ε x = radius hg ε (e x) := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun ψ => iSup_le fun h => ?_
    apply radius_ge hg (χ := chart e.symm ψ)
    apply (harmonic_iff e hg x r ε _).mp
    rwa [chart_roundtrip]
  · refine iSup_le fun r => iSup_le fun ξ => iSup_le fun h => ?_
    exact radius_ge _ ((harmonic_iff e hg x r ε ξ).mpr h)

end Curvature.Harmonic.SmallCarrier
