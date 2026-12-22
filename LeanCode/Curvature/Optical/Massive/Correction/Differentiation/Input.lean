import Curvature.Optical.Massive.FaceTraces.Reading
import Curvature.Optical.Planar.Trace.Slices

/-!
# Reading the input derivative in the fixed fibre

For `st:a16-massive:correction`, the ambient derivative lies in the
constant image almost everywhere, so its projected slices lift back
to the original derivative. The input increments use the continuous
representative, including at the two caps.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Sharp (X time slab time_open)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (length Represents WeakTime interval_integrable)
open EnergySpace (clock clock_eq)
open FaceTraces (Encoding H V G)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η s m : ℝ} {F : Family C₀ h η s}
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} {u : ℝ × X → Ambient p q}
    (J : Encoding W p q) (e : EnergySpace.Data F (J.bundle F) u)

def inputDerivative (t : ℝ) : H W := J.read.compLpL 2 volume (slice volume e.components.derivative t)

omit [FiniteDimensional ℂ W] in
theorem inputDerivative_ae :
    ∀ᵐ t ∂time s, (fun x => J.incl (inputDerivative J e t x)) =ᵐ[volume]
      (fun x => e.components.derivative (t,x)) := by
  filter_upwards [EnergySpace.slice_ae e.components.derivative_mem,
    Measure.ae_ae_of_ae_prod e.derivative_fixed] with t ht ht'
  filter_upwards [ht,ht',J.read.coeFn_compLpL (slice volume e.components.derivative t)]
    with x hx hx' hh
  rw [inputDerivative,hh,hx]
  exact J.incl_read (F.leaf (clock F 0)) 0 _ hx'

omit [FiniteDimensional ℂ W] in
theorem inputDerivative_bound :
    MemLp (inputDerivative J e) 2 (time s) ∧ eLpNorm (inputDerivative J e) 2 (time s) ≤ e.size := by
  obtain ⟨hm,he⟩ := Planar.mem_time_slices e.components.derivative_mem
  have hn : ∀ t, ‖inputDerivative J e t‖ ≤ ‖slice volume e.components.derivative t‖ :=
    fun t => (J.read.norm_compLp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) J.read_bound)
  refine ⟨hm.mono ((J.read.compLpL 2 volume).continuous.comp_aestronglyMeasurable hm.1)
    (.of_forall hn),(eLpNorm_mono hn).trans (he.trans_le ?_)⟩
  exact le_trans le_self_add (le_trans le_self_add le_self_add)

omit [FiniteDimensional ℂ W] in
theorem input_increment (d : FaceTraces.Data s W m)
    (hd : ∀ t, d.p t = J.read.compLpL 2 volume (e.components.trace t)) :
    ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, d.p (clock F b) - d.p (clock F a) =
      ∫ t in a..b, inputDerivative J e t := by
  obtain ⟨U,hU⟩ := Planar.time_representation F.time.1 e.components.mem
    e.components.derivative_mem e.components.weak
  have hv := e.components.value.unique (Planar.timeValue_of_represents e.components.mem hU) F.time.1
  have hm := (Planar.mem_time_slices e.components.derivative_mem).1
  rw [time_open] at hm
  intro a ha b hb
  have hc (t : ℝ) (ht : t ∈ Icc 0 s) : (clock F t).val = t := by
    rw [clock,dif_pos ht]
  rw [hd,hd,hc b hb,hc a ha,hv ha,hv hb,← map_sub,hU.increment a ha b hb]
  exact ((J.read.compLpL 2 volume).intervalIntegral_comp_comm
    (interval_integrable (hm.integrable (by norm_num)) ha hb)).symm

end Curvature.Optical.Massive.Correction.Differentiation
