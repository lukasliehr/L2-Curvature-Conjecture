import Curvature.Optical.Massive.EnergySpace.Weak
import Curvature.Optical.Massive.EnergySpace.Contract

/-!
# Weighted tests for finite lists with a constant projection

A closed component list is read in its ambient parallel frame,
including every real copy used for complex values. Testing in
each summand agrees with the single Cartesian equation on the
orthogonal sum.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class Hs axis Gradient testD HasWeakDeriv integrable_test_smul)
open Bridge (Loc mem_loc)

variable {s : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {v : Base → Ambient p q} {w : Base → Gradient 2 (Ambient p q)}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def part (w : Base → Gradient 2 (Ambient p q)) (a : ι) (z : Base) :
    Gradient 2 (ListSpace (p a + q a)) := WithLp.toLp 2 fun i => w z i a

theorem part_mem (hw : MemLp w 2 (slab s)) (a : ι) : MemLp (part w a) 2 (slab s) :=
  memLp_piLp_iff.mpr fun i => (hw.eval_piLp i).eval_piLp a

def read (p q : ι → ℕ) (a : ι) : Ambient p q →L[ℝ] ListSpace (p a + q a) :=
  PiLp.proj 2 (𝕜 := ℝ) (fun b => ListSpace (p b + q b)) a

theorem assemble {g : Base → Ambient p q} (hv : Loc s v) (hg : Loc s g) (i : Fin 2)
    (h : ∀ a, HasWeakDeriv volume (openSlab s) [Bridge.dir i]
      (read p q a ∘ v) (read p q a ∘ g)) :
    HasWeakDeriv volume (openSlab s) [Bridge.dir i] v g := by
  refine ⟨hv,hg,fun φ => ?_⟩
  apply PiLp.ext
  intro a
  change read p q a (∫ z, φ z • g z) = read p q a (((-1:ℝ) ^ [Bridge.dir i].length) • ∫ z, testD [Bridge.dir i] φ z • v z)
  rw [← (read p q a).integral_comp_comm (integrable_test_smul hg φ),map_smul,
    ← (read p q a).integral_comp_comm (integrable_test_smul hv _)]
  simpa only [map_smul,Function.comp_apply] using (h a).equation φ

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η : ℝ} (D : Leaves C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)

def Weighted (v : Base → Ambient p q) (w : Base → Gradient 2 (Ambient p q)) : Prop :=
  ∀ a, D.WeakGradient (read p q a ∘ v) (part w a)

theorem part_frame (F : Family C₀ h η s) (w : Base → Gradient 2 (Ambient p q)) (a : ι) :
    part (frame F w) a = frame F (part w a) := by
  funext z
  apply PiLp.ext
  intro i
  change read p q a (∑ j, F.e z.1 z.2 i j • w z j) =
    ∑ j, F.e z.1 z.2 i j • part w a z j
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

theorem weighted_list (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s)) :
    Weighted D v (frame (D.family hc) w) ↔ (listShift (D.family hc) p q).Weak v w := by
  have he (a : ι) := weighted_iff D hc ((read p q a).comp_memLp' hv) (part_mem hw a)
  constructor
  · intro hW i
    have hg := ((mem_loc hw).add ((listShift (D.family hc) p q).local_apply hv))
    refine assemble (mem_loc hv) ((PiLp.proj 2 (𝕜 := ℝ)
      (fun _ : Fin 2 => Ambient p q) i).locallyIntegrableOn_comp hg) i ?_
    intro a
    have ha := hW a
    rw [part_frame] at ha
    exact (he a).mp ha i
  intro hW a
  rw [part_frame]
  exact (he a).mpr fun i => (hW i).postcomp (read p q a)

include hc

theorem weighted_spatial (hv : MemLp v 2 (slab s)) :
    (∃ w, MemLp w 2 (slab s) ∧ Weighted D v w) ↔
      ∃ U : ℝ → Hs.realSpace 1 2 (Ambient p q), Spatial s v U := by
  rw [← (listShift (D.family hc) p q).iff_spatial hv]
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨_,unframe_mem (D.family hc) hw,(weighted_list D hc hv (unframe_mem _ hw)).mp ?_⟩
    intro a
    exact (h a).congr EventuallyEq.rfl
      ((frame_unframe_ae (D.family hc) w).symm.mono fun z hz => PiLp.ext fun i =>
        congrArg (fun y : Gradient 2 (Ambient p q) => y i a) hz)
  rintro ⟨w,hw,h⟩
  exact ⟨_,frame_mem _ hw,(weighted_list D hc hv hw).mpr h⟩

theorem weighted_data {R : (D.family hc).Bundle p q} (hR : constant (D.family hc) R)
    (hf : fixed (D.family hc) R v) (hv : MemLp v 2 (slab s))
    (hw : MemLp w 2 (slab s)) (hh : Weighted D v w)
    {g : Base → Ambient p q} (hg : MemLp g 2 (slab s)) (hd : Hodge.WeakTime s v g) :
    Nonempty (Data (D.family hc) R v) := by
  obtain ⟨U,hU⟩ := (weighted_spatial D hc hv).mp ⟨w,hw,hh⟩
  obtain ⟨d,hdx,hx⟩ := (spatial_iff hv).mp ⟨U,hU⟩
  exact (data_iff _ _ hR v).mpr ⟨hf,(components_iff D.time.1).mp
    ((Sharp.Euclidean.inEnergy_iff D.time.1).mpr ⟨hv,g,d,hg,hdx,hd,hx⟩)⟩

end Curvature.Optical.Massive.EnergySpace
