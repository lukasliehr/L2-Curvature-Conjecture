import Curvature.WaveAtlas.Construction.Constants

/-!
# Propagation margins in the original patches

The same strict radius works in every original core and on the
untranslated end. The smaller open slab lies strictly inside the
filled interval, where all initial derivatives are ordinary ones.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
open Einstein (point spacetime spacePart)
open Einstein.Filled (Packet Data required)
open Einstein.Iteration (openSlab isOpen_openSlab)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

theorem margin {ι : Type*} (i : Option ι) {x : X} (hx : x ∈ Domains.Ω r R i)
    (hr : 0 < r) : ENNReal.ofReal (r/8) ≤ infEDist x (Domains.O r R i : Set X)ᶜ := by
  apply le_infEDist.mpr
  intro y hy
  rw [edist_dist,dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  cases i with
  | none =>
    have h₁ : R + r/2 < ‖x‖ := hx
    have h₂ : ‖y‖ ≤ R + r/4 := le_of_not_gt hy
    linarith [norm_sub_norm_le x y]
  | some i =>
    have h₁ : ‖x‖ < 13*r/8 := hx
    have h₂ : 7*r/4 ≤ ‖y‖ := le_of_not_gt hy
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le y x]

namespace Constants
variable (c : Constants L Λ M)

theorem sub : openSlab (2*c.T) ⊆ openSlab (2*c.aW) :=
  fun _ hz => Ioo_subset_Ioo (by linarith [c.T_lt,c.positive])
    (by linarith [c.T_lt,c.positive]) hz

theorem strict (i : L.Patches) :
    Einstein.NormalFlow.slab (2*c.T) (Domains.Ω r R i) ⊆
      Einstein.CanonicalSlab.strictRegion (2*c.aW) (Einstein.Filled.cW c.lower)
        (Domains.O r R i) := by
  intro z hz
  have ht : |z 0| < 2*c.T := abs_lt.mpr hz.1
  have hl := (mul_lt_mul_of_pos_left ht c.cW_pos).trans c.T_wave
  exact ⟨c.sub hz.1,(ENNReal.ofReal_lt_ofReal_iff (by linarith [L.r_mem.1])).mpr hl |>.trans_le
    (margin i (x := spacePart z) hz.2 L.r_mem.1)⟩

theorem data {G : Einstein.X → Einstein.Sym 4} {h k : Einstein.CanonicalData.Field}
    (hd : Einstein.HasData (openSlab (2*c.aW)) G (Einstein.CanonicalData.g₀ h)
      (Einstein.CanonicalData.g₁ h k)) :
    Einstein.HasData (openSlab (2*c.T)) G (Einstein.CanonicalData.g₀ h)
      (Einstein.CanonicalData.g₁ h k) := by
  intro x hx
  obtain ⟨hh,hk⟩ := hd x (c.sub hx)
  rw [Einstein.jetWithin_eq (mem_interior_iff_mem_nhds.mpr
    ((isOpen_openSlab _).mem_nhds (c.sub hx)))] at hk
  rw [Einstein.jetWithin_eq (mem_interior_iff_mem_nhds.mpr
    ((isOpen_openSlab _).mem_nhds hx))]
  exact ⟨hh,hk⟩

end Constants
end Curvature.WaveAtlas.Construction
