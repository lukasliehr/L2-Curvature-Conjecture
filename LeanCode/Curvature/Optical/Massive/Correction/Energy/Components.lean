import Curvature.Optical.Massive.FaceTraces
import Curvature.Optical.Massive.EnergyProduct.Bulk

/-!
# Component energy of the corrected gradient

Step 2 of `st:a16-massive:correction`. A continuous pivot path with
the differentiated time identity and an integrated spatial
representative gives the actual weak derivatives on the open slab.
The initial class is identified before passing to the energy size.
-/

open Filter MeasureTheory Set TopologicalSpace Module FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Correction.Energy

open Sharp (X Cutoff time slab)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (WeakTime)
open EnergySpace (clock clock_eq Components Spatial)
open FaceTraces (H V G Y)
open Slice (half)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η s : ℝ} (F : Family C₀ h η s)
    (χ : Cutoff) {f : ℝ × X → W} {v : ℝ → Hs.realSpace 1 2 W}
    {U : Time s → H W} {g : ℝ → H W}

local instance : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1

include χ in
theorem real_half_le (u : H W) :
    realSize (1/2) u ≤ 20 * Sharp.hSize (1/2) (𝓕 u : H W) := by
  have hh := (Sharp.project_square_sum χ (1/2) u).2
  rw [show ENNReal.ofReal ((14:ℝ)^(2*|(1:ℝ)/2|)) = 14 by norm_num] at hh
  simp only [Arrays.project_realification] at hh
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow]
  exact ((EnergySpace.lower χ u).trans (mul_le_mul_right hh _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_left (by norm_num) _)

include χ in
theorem cap (w : Y W) :
    ∃ z : Hs.realSpace (1/2) 2 W, Hs.realPhysical half.1.le z = Hs.physical half.1.le w ∧
      ‖z‖ₑ ≤ 20 * ‖w‖ₑ := by
  let u := Hs.physical half.1.le w
  have he : Sharp.hSize (1/2) (𝓕 u : H W) = ‖w‖ₑ :=
    Slice.Transfer.physical_size u rfl
  have hb := real_half_le χ u
  rw [he] at hb
  obtain ⟨z,hz⟩ := (Sums.size_finite_iff half.1.le u).mp
    (hb.trans_lt (by finiteness))
  have ha := Sharp.Euclidean.realSize_physical half.1.le z
  rw [hz] at ha
  exact ⟨z,hz,ha.symm.trans_le hb⟩

omit [CompleteSpace W] [FiniteDimensional ℂ W] [InnerProductSpace ℂ W] in
theorem path_value (hu : Continuous U)
    (he : ∀ᵐ t : Time s ∂intervalMeasure s, (fun x => f (t,x)) =ᵐ[volume] U t) :
    Hodge.TimeValue s f (U ∘ clock F) := by
  constructor
  · rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun t : Time s => U (clock F t))
    simp only [clock_eq]; exact hu
  rw [← Planar.Bands.map_dt,(MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff]
  filter_upwards [he] with t ht
  rw [Function.comp_apply,clock_eq]
  exact ht.symm

omit [CompleteSpace W] in
theorem spatial_mem (hf : StronglyMeasurable f) (hv : EnergySpace.Spatial s f v) :
    MemLp f 2 (slab s) := by
  refine ⟨hf.aestronglyMeasurable,?_⟩
  rw [slab,Fourier.ProductL2.norm_eq hf (F := fun t => Hs.realPhysical zero_le_one (v t))
    (hv.ae.mono fun _ h => h.symm)]
  refine (eLpNorm_mono fun t => ?_).trans_lt hv.mem.2
  rw [Hs.realPhysical_norm]
  exact Hs.physical_norm_le _ _

theorem weak_slab (hf : StronglyMeasurable f) (hm : MemLp f 2 (slab s))
    (hu : Hodge.TimeValue s f (U ∘ clock F)) (hg : MemLp g 2 (time s))
    (hw : WeakTime 0 s (U ∘ clock F) g) :
    ∃ d : ℝ × X → W, MemLp d 2 (slab s) ∧ Hodge.WeakTime s f d ∧
      (∀ᵐ t ∂time s, (fun x => d (t,x)) =ᵐ[volume] g t) ∧
      eLpNorm d 2 (slab s) = eLpNorm g 2 (time s) := by
  obtain ⟨d,hd,he⟩ := Fourier.ProductL2.joint_ae hg.1
  have hn : eLpNorm d 2 (slab s) = eLpNorm g 2 (time s) := Fourier.ProductL2.norm_eq hd he
  have hD : MemLp d 2 (slab s) := ⟨hd.aestronglyMeasurable,hn.trans_lt hg.2⟩
  refine ⟨d,hD,?_,he,hn⟩
  have ha : slice volume f =ᵐ[time s] U ∘ clock F :=
    hu.ae.mono fun _ h => Fourier.ProductL2.slice_of_ae h.symm
  have hb : slice volume d =ᵐ[time s] g :=
    he.mono fun _ h => Fourier.ProductL2.slice_of_ae h
  rw [slab,Sharp.time_open] at hm hD
  rw [Sharp.time_open] at ha hb
  apply (Fourier.TimeSlices.weak_time_slices hm hD hf hd).mpr
  intro φ
  exact (integral_congr_ae (ha.mono fun t h => congrArg (deriv φ t • ·) h)).trans
    ((hw φ).trans (congrArg Neg.neg
      (integral_congr_ae (hb.symm.mono fun t h => congrArg (φ t • ·) h))))

include χ in
theorem components (hf : StronglyMeasurable f) (hv : EnergySpace.Spatial s f v)
    (hu : Continuous U)
    (he : ∀ᵐ t : Time s ∂intervalMeasure s, (fun x => f (t,x)) =ᵐ[volume] U t)
    (hg : MemLp g 2 (time s)) (hw : WeakTime 0 s (U ∘ clock F) g)
    {w : Y W} (h₀ : Hs.physical half.1.le w = U (clock F 0)) :
    ∃ d : EnergySpace.Components s f, (∀ t : Time s, d.trace t = U t) ∧
      (∀ᵐ t ∂time s, (fun x => d.derivative (t,x)) =ᵐ[volume] g t) ∧
      d.size ≤ eLpNorm v 2 (time s) + eLpNorm g 2 (time s) + 20 * ‖w‖ₑ := by
  obtain ⟨z,hz,hn⟩ := cap χ w
  have h₁ := spatial_mem hf hv
  have h₂ := path_value F hu he
  obtain ⟨d,hd,hD,ht,hb⟩ := weak_slab F hf h₁ h₂ hg hw
  refine ⟨⟨v,d,U ∘ clock F,z,h₁,hv,hd,hD,h₂,hz.trans h₀⟩,
    fun t => congrArg U (clock_eq F t),ht,?_⟩
  change eLpNorm v 2 _ + eLpNorm d 2 _ + ‖z‖ₑ ≤ _
  rw [hb]
  exact add_le_add le_rfl hn

end Curvature.Optical.Massive.Correction.Energy
