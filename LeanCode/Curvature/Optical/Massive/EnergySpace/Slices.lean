import Curvature.Optical.Planar.Trace.Slices
import Curvature.Sharp.Euclidean.Energy
import Curvature.Sharp.Frame.Gradient.Approximation

/-!
# Weak spatial derivatives of arbitrary bulk representatives

In `st:fm110-2:energy-space` the bulk identities are unweighted.
Use strongly measurable versions only for the slicing theorem.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice slice_of_ae)
open Sharp.Frame

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {v w : ℝ × X → V} {g : ℝ × X → Gradient 2 V}

local instance : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1

theorem slice_ae (hv : MemLp v 2 (slab s)) :
    ∀ᵐ t ∂time s, ⇑(slice volume v t) =ᵐ[volume] fun x => v (t,x) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  have h₁ := Fourier.ProductL2.represents (μ := time s) (ν := volume) (hv.toLp v)
  have h₂ := Fourier.ProductL2.toSlices_toLp (μ := time s) (ν := volume) hv
  filter_upwards [h₁,h₂,Measure.ae_ae_of_ae_prod hv.coeFn_toLp] with t ht he hh
  rw [← he]
  exact ht.symm.trans hh

theorem spatial_slices (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s)) (a : X) :
    HasWeakDeriv volume (openSlab s) [(0,a)] v w ↔
      ∀ᵐ t ∂time s, HasWeakDeriv volume ⊤ [a] (fun x => v (t,x)) (fun x => w (t,x)) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let v' := hv.1.mk v
  let w' := hw.1.mk w
  have he : v =ᵐ[slab s] v' := hv.1.ae_eq_mk
  have hd : w =ᵐ[slab s] w' := hw.1.ae_eq_mk
  have h₁ : MemLp v' 2 ((Fourier.TimeSlices.length 0 s).prod volume) := by
    rw [← Sharp.time_open]
    exact hv.ae_eq he
  have h₂ : MemLp w' 2 ((Fourier.TimeSlices.length 0 s).prod volume) := by
    rw [← Sharp.time_open]
    exact hw.ae_eq hd
  have ht := Fourier.TimeSlices.weak_space_slices (I := Fourier.TimeSlices.window 0 s)
    h₁ h₂ hv.1.stronglyMeasurable_mk hw.1.stronglyMeasurable_mk a
  rw [Sharp.time_open]
  have he' : ∀ᵐ t ∂time s, (fun x => v (t,x)) =ᵐ[volume] fun x => v' (t,x) :=
    Measure.ae_ae_of_ae_prod he
  have hd' : ∀ᵐ t ∂time s, (fun x => w (t,x)) =ᵐ[volume] fun x => w' (t,x) :=
    Measure.ae_ae_of_ae_prod hd
  rw [Sharp.time_open] at he' hd'
  rw [Sharp.slab_open] at he hd
  constructor
  · intro h
    filter_upwards [ht.mp (h.congr he hd),he',hd'] with t hh h₃ h₄
    exact hh.congr (ae_restrict_of_ae h₃.symm) (ae_restrict_of_ae h₄.symm)
  intro h
  refine HasWeakDeriv.congr (ht.mpr ?_) he.symm hd.symm
  filter_upwards [h,he',hd'] with t hh h₃ h₄
  exact hh.congr (ae_restrict_of_ae h₃) (ae_restrict_of_ae h₄)

theorem slice_iff (hv : MemLp v 2 (slab s)) (hg : MemLp g 2 (slab s)) :
    SliceGradient s v g ↔
      ∀ i, HasWeakDeriv volume (openSlab s) [(0,axis i)] v (fun z => g z i) := by
  simp_rw [fun i => spatial_slices hv (hg.eval_piLp i) (axis i)]
  refine ⟨fun h i => h.weak.mono fun _ hh => hh.2 i,fun h => ⟨hg,?_⟩⟩
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact ⟨(ht 0).source,ht⟩

/-- A Bochner H¹ section with a specified a.e. joint representative. -/
structure Spatial (s : ℝ) (v : ℝ × X → V) (U : ℝ → Hs.realSpace 1 2 V) : Prop where
  mem : MemLp U 2 (time s)
  ae : ∀ᵐ t ∂time s, ⇑(Hs.realPhysical zero_le_one (U t)) =ᵐ[volume] fun x => v (t,x)

variable {U : ℝ → Hs.realSpace 1 2 V}

theorem Spatial.gradient (h : Spatial s v U) :
    ∃ g, SliceGradient s v g ∧
      ∀ᵐ t ∂time s, ⇑(Physical.grad (U t)) =ᵐ[volume] fun x => g (t,x) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  letI : ProperSpace (Gradient 2 V) := FiniteDimensional.proper ℝ _
  have hm := Physical.continuous_grad.comp_aestronglyMeasurable h.mem.1
  obtain ⟨g,hg,hg'⟩ := Fourier.ProductL2.joint_ae hm
  refine ⟨g,⟨⟨hg.aestronglyMeasurable,?_⟩,?_⟩,hg'.mono fun _ ht => ht.symm⟩
  · rw [slab,Fourier.ProductL2.norm_eq hg hg']
    refine (eLpNorm_mono fun t => ?_).trans_lt h.mem.2
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.real_norm_one_sq (Physical.weak (U t))]
    exact le_add_of_nonneg_left (sq_nonneg _)
  filter_upwards [hg',h.ae] with t ht he
  have hh := Physical.weak (U t)
  exact ⟨hh.1.congr (ae_restrict_of_ae he),fun i =>
    (hh.2 i).congr (ae_restrict_of_ae he) (ae_restrict_of_ae
      (ht.symm.mono fun _ hx => congrArg (fun z : Gradient 2 V => z i) hx))⟩

theorem Spatial.eq_ae (h : Spatial s v U) (hv : MemLp v 2 (slab s)) :
    (fun t => Hs.realPhysical zero_le_one (U t)) =ᵐ[time s] slice volume v := by
  filter_upwards [h.ae,slice_ae hv] with t he hh
  exact Lp.ext (he.trans hh.symm)

end Curvature.Optical.Massive.EnergySpace
