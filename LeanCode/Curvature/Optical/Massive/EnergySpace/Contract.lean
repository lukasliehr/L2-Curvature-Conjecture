import Curvature.Optical.Massive.EnergySpace.Data

/-!
# Consequences for real sums and constant projections

For `st:fm110-2:energy-space`, the weak Cartesian equations on
the actual family suffice to produce all Bochner data. The
derivative and the cap value are determined by the joint class.
A fixed real linear map only needs to preserve the two fixed
subspaces.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy Cutoff)
open Sharp.Euclidean (SliceGradient energy realSize)
open Sobolev (L2Class Hs Gradient axis)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ] {p q : ι → ℕ} {a b : κ → ℕ}
    {F : Family C₀ h η s} {R : F.Bundle p q} {Q : F.Bundle a b}
    {v : Base → Ambient p q}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

theorem of_weak (hc : constant F R) (hf : fixed F R v) (hv : MemLp v 2 (slab s))
    {w : Base → Gradient 2 (Ambient p q)} (hw : MemLp w 2 (slab s))
    (h : (listShift F p q).Weak v w)
    {g : Base → Ambient p q} (hg : MemLp g 2 (slab s)) (hd : Hodge.WeakTime s v g) :
    Nonempty (Data F R v) := by
  obtain ⟨U,hU⟩ := ((listShift F p q).iff_spatial hv).mp ⟨w,hw,h⟩
  obtain ⟨G,hG,hh⟩ := (spatial_iff hv).mp ⟨U,hU⟩
  exact (data_iff F R hc v).mpr ⟨hf,(components_iff F.time.1).mp
    ((Sharp.Euclidean.inEnergy_iff F.time.1).mpr ⟨hv,g,G,hg,hG,hd,hh⟩)⟩

namespace Data
variable (d : Data F R v)

theorem euclidean : energy s v ≤ ENNReal.ofReal (cost C₀ p q) * d.size := by
  obtain ⟨u,hu⟩ := (components_iff F.time.1).mpr ⟨d.components⟩
  rw [Sharp.Euclidean.energy_of_ae hu,cost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  exact (d.compare hu.symm).1.trans (mul_le_mul_left (le_mul_of_one_le_left zero_le
    (by norm_num)) _)

theorem trace (C : Cutoff) :
    ∃ U : ℝ → Hs.realSpace (1/2) 2 (Ambient p q),
      ContinuousOn U (Icc 0 s) ∧ U 0 = d.components.cap ∧
      ∀ t ∈ Icc 0 s, Hs.realPhysical (by norm_num) (U t) = d.components.trace t ∧
        ‖U t‖ₑ + eLpNorm (d.components.trace t) 4 volume ≤
          ENNReal.ofReal traceCost * ENNReal.ofReal (cost C₀ p q) * d.size := by
  obtain ⟨U,hU,hc,ht⟩ := d.components.half_trace F.time.1 C
  refine ⟨U,hU,hc,fun t hm => ⟨(ht t hm).1,(ht t hm).2.trans ?_⟩⟩
  rw [mul_assoc]
  exact mul_le_mul_right d.euclidean _

theorem classical (hv : ContinuousOn v (Strip s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    ⇑(d.components.trace t) =ᵐ[volume] fun x => v (t,x) :=
  d.components.value.classical F.time.1 hv ht

theorem congr {v' : Base → Ambient p q} (d' : Data F R v') (he : v =ᵐ[slab s] v') :
    d.size = d'.size := by
  letI : CompleteSpace (Ambient p q) := FiniteDimensional.complete ℝ _
  have ht := d.components.value.congr he |>.unique d'.components.value F.time.1
  have hd : d.components.derivative =ᵐ[slab s] d'.components.derivative := by
    rw [Sharp.slab_open] at he ⊢
    exact Sobolev.HasWeakDeriv.eq_of_source d.components.weak d'.components.weak he
  let A := listShift F p q
  have hh := ((A.recover d.components.mem d.mem d.weak).congr he EventuallyEq.rfl).unique
    (A.recover d'.components.mem d'.mem d'.weak)
  have hg : frame F d.gradient =ᵐ[slab s] frame F d'.gradient := by
    filter_upwards [hh,he] with z hz hv
    have hu : d.gradient z = d'.gradient z := by
      simp only [Pi.add_apply,Shift.apply,hv,add_left_inj] at hz
      exact hz
    exact PiLp.ext fun i => congrArg (fun w => eval w (F.e z.1 z.2 i)) hu
  rw [size,size,cap,cap,ht (left_mem_Icc.mpr F.time.1.le),eLpNorm_congr_ae he,
    eLpNorm_congr_ae hg,eLpNorm_congr_ae hd]

include d in
theorem map (C : Cutoff) (D : Ambient p q →L[ℝ] Ambient a b)
    (hc : constant F Q)
    (hD : ∀ x, (R (clock F 0)).P 0 x = x → (Q (clock F 0)).P 0 (D x) = D x) :
    ∃ d' : Data F Q (D ∘ v),
      d'.components.derivative =ᵐ[slab s] D ∘ d.components.derivative ∧
      (∀ t ∈ Icc 0 s, d'.components.trace t = D.compLpL 2 volume (d.components.trace t)) ∧
      d'.size ≤ ENNReal.ofReal (cost C₀ a b) * 20 * ENNReal.ofReal (cost C₀ p q) *
        ENNReal.ofReal ‖D‖ * d.size := by
  obtain ⟨u,hu⟩ := (components_iff F.time.1).mpr ⟨d.components⟩
  have hh : EnergySpace.fixed F Q (D ∘ v) := d.constraint.mono fun z hz => hD (v z) hz
  have he : (post D u).v =ᵐ[slab s] D ∘ v := hu.symm.fun_comp D
  obtain ⟨d'⟩ := (data_iff F Q hc _).mpr ⟨hh,⟨EnergySpace.components (post D u) he⟩⟩
  obtain ⟨ht,hv,_⟩ := d.components.agrees hu.symm
  obtain ⟨ht',hv',_⟩ := d'.components.agrees he
  refine ⟨d',ht'.symm.trans (ht.fun_comp D),fun t hm => ?_,?_⟩
  · rw [← hv' hm,← hv hm,post_value D u hm]
  have hb : u.size ≤ ENNReal.ofReal (cost C₀ p q) * d.size := by
    rw [← Sharp.Euclidean.energy_of_ae hu]
    exact d.euclidean
  exact d'.upper.trans ((mul_le_mul_right (((d'.components.equivalent he).1.trans
    (map_size C D u)).trans (mul_le_mul_right hb _)) _).trans_eq (by ring))

end Data
end Curvature.Optical.Massive.EnergySpace
