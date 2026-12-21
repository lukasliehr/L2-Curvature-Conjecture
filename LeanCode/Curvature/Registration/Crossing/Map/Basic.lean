import Curvature.Registration.Crossing.Map.Domain
import Curvature.Registration.Crossing.Metrics.Basic

/-!
# The comparison map and its image

For `sc:registration:crossing-cap`, compose the actual physical
coordinates, the common gauge comparison and the old registration
in inverse coordinates. The image is in the open past of the
reference metric throughout the comparison domain on both sides.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (X spacetime)
open Temporal (Model)

local notation "P" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → X} {G : X → Chart.Form X} {U₁ : Set X}
    {b T Cb δ : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : Harmonic.X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {D : Gauge.Map}
    {p : M} {y : X} {z : Model}

def Z (t : M → ℝ) (Y : M → X) (e : OpenPartialHomeomorph M Model)
    (D : Gauge.Map) : M → X :=
  Θ Y e ∘ D ∘ spacetime ∘ coordinates t Y

variable (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hD : Gauge.Comparison (O e) b (R b) (g₁ I g e) (g₂ Y G e) Cb D δ)

theorem Jm_spacetime (e : OpenPartialHomeomorph M Model) (z : Model) :
    Jm e (spacetime z) = e.symm z := by rw [Jm,Function.comp_apply,spacetime.symm_apply_apply]

include h in
theorem Z_coordinates (D : Gauge.Map) (hy : y ∈ O e) :
    Z t Y e D (Jm e y) = Θ Y e (D y) := by
  change Θ Y e (D (spacetime (coordinates t Y (e.symm (spacetime.symm y))))) = _
  rw [h.right hy,spacetime.apply_symm_apply]

include hD

theorem Z_target (hz : spacetime z ∈ D.source) : z ∈ e.target := by
  have he : spacetime.symm (spacetime z) ∈ e.target := hD.source hz
  rwa [spacetime.symm_apply_apply] at he

theorem Z_mem (hz : spacetime z ∈ D.source) : e.symm z ∈ Zdomain e D :=
  Zdomain_symm (Z_target hD hz) hz

theorem Z_mem_Jm (hy : y ∈ D.source) : Jm e y ∈ Zdomain e D :=
  Zdomain_symm (hD.source hy) (by rwa [spacetime.apply_symm_apply])

include h

theorem Z_cap_mem {x : Harmonic.X} (hx : x ∈ closedBall 0 (R b)) :
    ψb x ∈ Zdomain e D := by
  rw [← (h.cap x hx).2]
  exact Z_mem hD (hD.contains (Gauge.cap_point.mpr hx))

theorem Z_image_on (hp : p ∈ Zdomain e D) :
    Z t Y e D p ∈ U₁ ∧ Z t Y e D p 0 < 0 := by
  have hq : spacetime (coordinates t Y p) ∈ D.source := by rw [← h.eq]; exact hp.2
  exact h.past _ (Jm_mem (hD.target (D.map_source hq)))

theorem Z_image (hz : spacetime z ∈ D.source) :
    Z t Y e D (e.symm z) ∈ U₁ ∧ Z t Y e D (e.symm z) 0 < 0 :=
  Z_image_on h hD (Z_mem hD hz)

theorem Z_smooth : ContMDiffOn I P ∞ (Z t Y e D) (Zdomain e D) := by
  have hf : ContMDiffOn I P ∞ (spacetime ∘ coordinates t Y) (Zdomain e D) :=
    spacetime.contDiff.contMDiff.comp_contMDiffOn (h.forward.mono inter_subset_left)
  have hm : MapsTo (spacetime ∘ coordinates t Y) (Zdomain e D) D.source := by
    rw [← h.eq]
    exact fun _ hp => hp.2
  have hc : ContDiffOn ℝ ∞ (Θ Y e ∘ D) D.source :=
    (Θ_smooth h).comp hD.smooth (fun _ hx => hD.target (D.map_source hx))
  exact (contMDiffOn_iff_contDiffOn.mpr hc).comp hf hm

theorem Z_at (hz : spacetime z ∈ D.source) : ContMDiffAt I P ∞ (Z t Y e D) (e.symm z) :=
  (Z_smooth h hD).contMDiffAt ((Zdomain_open e D).mem_nhds (Z_mem hD hz))

theorem Z_germ_on [IsManifold I ∞ M] (hp : p ∈ Zdomain e D) :
    Identification.SmoothAt I (Z t Y e D) p :=
  smoothAt_interior (Zdomain_open e D) (Z_smooth h hD) hp (h.interior p hp.1)

theorem Z_germ [IsManifold I ∞ M] (hz : spacetime z ∈ D.source) :
    Identification.SmoothAt I (Z t Y e D) (e.symm z) :=
  Z_germ_on h hD (Z_mem hD hz)

end Curvature.Registration.Crossing
