import Curvature.Initial.Propagation.Norms.Volume

/-!
# Running suprema of continuous slice norms

Maximize over a fixed compact time set by clamping the last
coordinate to the current endpoint. The same proof applies to
finite and extended values.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation.Norms
open Parabolic.Graph (Field Ambient Label Plane Φ slope weight labels labels_mem W W_pos)
open Continuity (times box region dV a rho Prefix box_mono)
open GraphTail (Decay chart box_measurable tail tail_pos tail_le tail_integrable)
variable {b t A : ℝ} {g k : Field} {f dt F : Label → ℝ}
    (hp : Prefix b f dt) (hd : Local.Prepared 1 g k)
    (hb : -1 ≤ b) (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A)

def running (t : ℝ) (u : ℝ → ℝ≥0∞) := ⨆ s ∈ times t, u s

theorem running_continuous {u : ℝ → ℝ≥0∞} (hc : ContinuousOn u (times b)) :
    ContinuousOn (fun t => running t u) (times b) := by
  let L := times b
  let R (t : L) (s : L) := u (min t.val s.val)
  have hc' : Continuous (Function.uncurry R) :=
    hc.comp_continuous (f := fun z : L × L => min z.1.val z.2.val)
      (by fun_prop) fun z =>
      ⟨le_min z.1.property.1 z.2.property.1,(min_le_left _ _).trans z.1.property.2⟩
  have hh : IsCompact L := isCompact_Icc
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hh
  have he (t : L) : running t.val u = sSup (R t '' univ) := by
    rw [sSup_image]
    refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup₂_le fun s _ => ?_)
    · let r : L := ⟨s,hs.1,hs.2.trans t.property.2⟩
      exact le_iSup₂_of_le r (mem_univ _) (le_of_eq (congrArg u (min_eq_right hs.2).symm))
    exact le_iSup₂_of_le (min t.val s.val)
      ⟨le_min t.property.1 s.property.1,min_le_left _ _⟩ le_rfl
  rw [continuousOn_iff_continuous_restrict]
  exact (isCompact_univ.continuous_sSup (f := R) hc').congr (fun t => (he t).symm)

theorem sub_times (ht : t ∈ Icc (-1:ℝ) b) : t ∈ times b :=
  ⟨(by norm_num : (-2:ℝ) ≤ -1).trans ht.1,ht.2⟩

include hp hd hs hF in
theorem leaf_all : ContinuousOn (fun t => Continuity.leafSup t g f 2 F) (times b) := by
  have hc := hF.trace_continuous (continuous_rho hp hd) (rho_bound hd hs)
    (by norm_num : (1:ℝ) ≤ 2)
  have hh := running_continuous hc
  simpa only [running,GraphTail.trace,ENNReal.ofReal_ofNat,Continuity.leafSup] using hh

include hp hd in
theorem leaf (_hb : -1 ≤ b) (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (_hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A) :
    ContinuousOn (fun t => Continuity.leafSup t g f 2 F) (Icc (-1) b) :=
  (leaf_all hp hd hs hF).mono fun _ ht => sub_times ht

end Curvature.Initial.Propagation.Norms
