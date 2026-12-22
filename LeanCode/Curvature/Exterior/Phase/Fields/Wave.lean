import Curvature.Exterior.Phase.Fields.Basic
import Curvature.Exterior.GraphLapse.Coefficients.Basic

/-!
# Joint spatial and angular smoothness of the physical wave

Step 3 of `st:a16-exterior:phase`. Use the cap formula for the
wave on each slice. The spatial derivative of the normal is taken
with the angular variable fixed and remains jointly smooth.
-/

open Filter Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Sphere Space)
open RicciCoordinates (Γ form)
open Sobolev (axis)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem smooth_divergence (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => WaveFormula.divergence d t z.1 z.2) := by
  have hn := smooth_N d ht
  have hg (i j : Fin 3) : ContDiff ℝ ∞ (Γ (WaveFormula.spatial d t) i i j) :=
    contDiffOn_univ.mp (GraphLapse.smooth_Γ isOpen_univ (d.smooth_g.spatial ht).contDiffOn
      (fun x _ => WaveFormula.positive d ht x) i i j)
  refine ContMDiff.add (ContMDiff.sum fun i _ => ?_)
    (ContMDiff.sum fun i _ => ContMDiff.sum fun j _ => ?_)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp
      ((Optical.PreparedInitial.spatial hn).clm_apply (contMDiff_const (c := axis i)))
  · exact ((hg i j).contMDiff.comp contMDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp hn)

theorem smooth_second (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => form (WaveFormula.k d t z.1)
      (WaveFormula.N d t z.1 z.2) (WaveFormula.N d t z.1 z.2)) := by
  have hn (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (smooth_N d ht)
  have hk (i j : Fin 3) : ContDiff ℝ ∞ (fun x => WaveFormula.k d t x i j) :=
    (RicciCoordinates.coord i j).contDiff.comp (WaveFormula.k_slice d ht)
  simp only [RicciCoordinates.form_apply]
  exact ContMDiff.sum fun i _ => ContMDiff.sum fun j _ =>
    ((hk i j).contMDiff.comp contMDiff_fst).mul ((hn i).mul (hn j))

theorem smooth_wave (hm : WaveFormula.Maximal d) (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (wave d t) := by
  have he : wave d t = fun z : Space × Sphere => -(WaveFormula.b d t z.1 z.2)⁻¹ *
      (WaveFormula.divergence d t z.1 z.2 + form (WaveFormula.k d t z.1)
        (WaveFormula.N d t z.1 z.2) (WaveFormula.N d t z.1 z.2)) :=
    funext fun _ => WaveFormula.wave_formula d hm ht _ _
  rw [he]
  exact (smooth_rate d ht).neg.mul ((smooth_divergence d ht).add (smooth_second d ht))

end Curvature.Exterior.Phase
