import Curvature.Exterior.WaveFormula
import Curvature.Optical.PreparedInitial.Spatial

/-!
# Physical fields of an affine-cap phase

For Step 3 of `st:a16-exterior:phase`, freeze the original physical
time and keep the sphere as a manifold. In particular the spatial
gradient of the phase is smooth jointly with the angle, including
for either of the two allowed time faces.
-/

open Filter Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Phase

open Angular (Sphere Space)
open Einstein (Mat)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)

def rho (t : ℝ) (z : Space × Sphere) := d.u (t,z) - t - ⟪z.1,z.2.val⟫

def lapse (t : ℝ) (z : Space × Sphere) := WaveFormula.b d t z.1 z.2 - 1

def momentum (t : ℝ) (z : Space × Sphere) := Optical.NormalData.momentum d.u t z.1 z.2 - z.2.val

def normal (t : ℝ) (z : Space × Sphere) :=
  WaveFormula.N d t z.1 z.2 - Star.NStar (d.g (t,z.1))⁻¹ z.2

def wave (t : ℝ) (z : Space × Sphere) := WaveFormula.wave d t z.1 z.2

theorem smooth_direction : ContMDiff I 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => z.2.val) :=
  (contMDiff_coe_sphere (n := 2)).comp contMDiff_snd

theorem smooth_rho (ht : t ∈ Icc 0 S) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (rho d t) := by
  have hp : ContDiff ℝ ∞ (fun u : Space × Space => ⟪u.1,u.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact ((d.smooth_u.spatial_prod ht).sub contMDiff_const).sub
    (hp.contMDiff.comp (contMDiff_fst.prodMk_space smooth_direction))

theorem smooth_p (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere =>
      Optical.NormalData.momentum d.u t z.1 z.2) :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.contMDiff.comp
    (Optical.PreparedInitial.spatial (Optical.NormalData.slice_smooth d.smooth_u ht))

theorem smooth_momentum (ht : t ∈ Icc 0 S) : ContMDiff I 𝓘(ℝ,Space) ∞ (momentum d t) :=
  (smooth_p d ht).sub smooth_direction

private theorem on_pair {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {g : Space → E}
    {p : Space × Sphere → Space} {u : E × Space → T} {z : Space × Sphere}
    (hg : ContDiff ℝ ∞ g) (hp : ContMDiff I 𝓘(ℝ,Space) ∞ p)
    (hu : ContDiffAt ℝ ∞ u (g z.1,p z)) :
    ContMDiffAt I 𝓘(ℝ,T) ∞ (fun v => u (g v.1,p v)) z :=
  hu.contMDiffAt.comp z (((hg.contMDiff.comp contMDiff_fst).prodMk_space hp) z)

theorem smooth_b (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => WaveFormula.b d t z.1 z.2) := by
  intro z
  have hs := Star.smooth_inverse (WaveFormula.positive d ht z.1) (d.nonzero t ht z.1 z.2)
  exact on_pair (z := z) (d.smooth_g.spatial ht) (smooth_p d ht) hs.snd.snd.fst

theorem smooth_rate (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => (WaveFormula.b d t z.1 z.2)⁻¹) := by
  intro z
  have hs := Star.smooth_inverse (WaveFormula.positive d ht z.1) (d.nonzero t ht z.1 z.2)
  simp only [WaveFormula.b,Star.β,inv_inv]
  exact on_pair (z := z) (d.smooth_g.spatial ht) (smooth_p d ht) hs.snd.fst

theorem smooth_lapse (ht : t ∈ Icc 0 S) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (lapse d t) :=
  (smooth_b d ht).sub contMDiff_const

theorem smooth_N (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => WaveFormula.N d t z.1 z.2) := by
  intro z
  have hs := Star.smooth_inverse (WaveFormula.positive d ht z.1) (d.nonzero t ht z.1 z.2)
  exact on_pair (z := z) (d.smooth_g.spatial ht) (smooth_p d ht) hs.snd.snd.snd

theorem smooth_NStar (ht : t ∈ Icc 0 S) :
    ContMDiff I 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => Star.NStar (d.g (t,z.1))⁻¹ z.2) := by
  intro z
  have hs := Star.smooth_inverse (WaveFormula.positive d ht z.1)
    (ne_zero_of_mem_unit_sphere z.2)
  exact on_pair (z := z) (d.smooth_g.spatial ht) smooth_direction hs.snd.snd.snd

theorem smooth_normal (ht : t ∈ Icc 0 S) : ContMDiff I 𝓘(ℝ,Space) ∞ (normal d t) :=
  (smooth_N d ht).sub (smooth_NStar d ht)

end Curvature.Exterior.Phase
