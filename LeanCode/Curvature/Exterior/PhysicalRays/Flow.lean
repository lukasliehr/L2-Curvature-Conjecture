import Curvature.Exterior.PhysicalRays.Basic
import Curvature.Calculus.ClosedFlow

/-!
# Backward physical flow on the whole time interval

For `st:fd094-2:physical-rays`, it suffices to solve for position.
The velocity evaluated at the phase momentum is smooth everywhere
on the slab. The global speed estimate gives a compact ball for every
maximal solution, with no restriction to a momentum shell.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Exterior.PhysicalRays

open Angular (Sphere Space ChartPlane)
open Calculus.ClosedFlow
open Optical (parameterField)

local notation "T" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {Λ R R₀ S s : ℝ} (d : ScaledPhase Λ R R₀ S)

/-- Position velocity after substituting the physical momentum. -/
def drift (z : ℝ × Space × Sphere) := d.V z.1 z.2.1 (d.p z.1 z.2.1 z.2.2)

theorem regular : Regular ChartPlane 0 (S/R) univ (drift d) := by
  intro w
  let e := chartAt ChartPlane w
  rintro ⟨t,Y,z⟩ ⟨ht,-,hz⟩
  have hp := d.p_germ ht Y (chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) w)
    (e.map_target hz)
  rw [e.right_inv hz] at hp
  have hh := hp.regular ⟨ht,mem_univ _⟩
  have hv := (d.V_germ ht Y (d.p_ne_zero ht Y (e.symm z))).regular ⟨ht,mem_univ _⟩
  have hi : ContDiffWithinAt ℝ ∞ (id : ℝ × Space × ChartPlane → ℝ × Space × ChartPlane)
      (Optical.Slab.side d.J (Space × ChartPlane)) (t,Y,z) := contDiffWithinAt_id
  have hm : MapsTo (fun p : ℝ × Space × ChartPlane =>
      (p.1,p.2.1,d.p p.1 p.2.1 (e.symm p.2.2))) (Optical.Slab.side d.J (Space × ChartPlane))
      (Optical.Slab.side d.J (Space × Space)) := fun _ h => ⟨h.1,mem_univ _⟩
  have hsub : d.J ×ˢ univ ×ˢ e.target ⊆ Optical.Slab.side d.J (Space × ChartPlane) :=
    fun _ h => ⟨h.1,mem_univ _⟩
  exact (hv.comp (t,Y,z) (hi.fst.prodMk (hi.snd.fst.prodMk hh)) hm).mono hsub

def position (s : ℝ) : Family := paramEval 0 (S/R) univ (drift d) s

def covector (s : ℝ) (z : ℝ × Space × Sphere) :=
  d.p z.1 (position d s z) z.2.2

theorem full_interval (hs : s ∈ d.J) (Y : Space) (w : Sphere) :
    d.J ⊆ times 0 (S/R) univ (parameterField (drift d) w) s Y := by
  have hv := (regular d).fixed w
  have h := maximal d.end_pos isOpen_univ hv hs (mem_univ Y)
  apply covers d.end_pos isOpen_univ hv hs (mem_univ Y)
    (isCompact_closedBall Y (√Λ * (S/R))) (subset_univ _)
  intro t ht
  have hi := h.solution.interval.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    h.solution.hasDerivWithinAt (C := √Λ)
    (fun v h₁ => d.speed h₁.1 _ (d.p_ne_zero h₁.1 _ w)) h.initial.1 ht
  rw [h.initial.2,Real.norm_eq_abs] at hi
  rw [mem_closedBall,dist_eq_norm]
  exact hi.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith only [ht.1.1,hs.2],by linarith only [ht.1.2,hs.1]⟩) (Real.sqrt_nonneg _))

theorem flow (hs : s ∈ d.J) (Y : Space) (w : Sphere) :
    position d s (s,Y,w) = Y ∧ ∀ t ∈ d.J,
      HasDerivWithinAt (fun v => position d s (v,Y,w))
        (d.V t (position d s (t,Y,w)) (covector d s (t,Y,w))) d.J t := by
  have h := parameter_maximal d.end_pos isOpen_univ (regular d) hs (mem_univ Y) w
  have hI := full_interval d hs Y w
  exact ⟨h.initial.2,fun t ht => (h.solution.hasDerivWithinAt t (hI ht)).mono hI⟩

theorem smooth_position (hs : s ∈ d.J) :
    ContMDiffOn T 𝓘(ℝ,Space) ∞ (position d s) (d.J ×ˢ univ) :=
  (parameter_flow d.end_pos isOpen_univ (regular d) hs).2.mono
    fun z hz => full_interval d hs z.2.1 z.2.2 hz.1

theorem smooth_covector (hs : s ∈ d.J) :
    ContMDiffOn T 𝓘(ℝ,Space) ∞ (covector d s) (d.J ×ˢ univ) := by
  have hi : ContMDiffOn T T ∞
      (fun z : ℝ × Space × Sphere => (z.1,position d s z,z.2.2)) (d.J ×ˢ univ) :=
    contMDiff_fst.contMDiffOn.prodMk ((smooth_position d hs).prodMk
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
  exact d.smooth_p.comp hi
    fun _ hz => ⟨hz.1,mem_univ _⟩

end Curvature.Exterior.PhysicalRays
