import Curvature.Optical.Bootstrap.GraphSource.Paths
import Curvature.Optical.Bootstrap.Blocks.Norms.Trace
import Curvature.Optical.Bootstrap.Resolvent.Products.Linear
import Curvature.Optical.Planar.Euclidean.Assembly

/-!
# Continuous lists in the joint transport argument

For `st:fd112-2:mass` retain the actual spatial classes at every
time, including the caps. An estimate on a source controls its
primitive and keeps the integrability of the source on almost
every ray.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time primitive)
open Heat.Parameter (Time)
open Planar.Bands (realFourier)
open Planar.Euclidean (Output)

variable {E : Type*} [NormedAddCommGroup E]

structure Path (s : ℝ) (u : PlaneEvent → E) : Prop where
  mem : MemLp u 2 (slab s)
  continuous : ClassicalPath (s := s) u

structure Estimate [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Cutoff) (s : ℝ) (u : PlaneEvent → E) (B : ℝ≥0∞) : Prop where
  output : Output s u
  bound : realFourier C ⊤ s (primitive s u) ≤ B

variable {s : ℝ} {u v : PlaneEvent → E}

omit [NormedAddCommGroup E] in
theorem bulk_of_rays (he : ∀ᵐ x ∂volume, ∀ t : ℝ, u (t,x) = v (t,x)) :
    u =ᵐ[slab s] v :=
  (Measure.quasiMeasurePreserving_snd.ae he).mono fun z hz => hz z.1

namespace Path

theorem add (hu : Path s u) (hv : Path s v) : Path s (u+v) :=
  ⟨hu.mem.add hv.mem,hu.continuous.add hv.continuous⟩

theorem neg (hu : Path s u) : Path s (-u) := by
  obtain ⟨a,ha,he⟩ := hu.continuous
  exact ⟨hu.mem.neg,_,ha.neg,fun t => (Lp.coeFn_neg _).trans (he t).neg⟩

theorem sub (hu : Path s u) (hv : Path s v) : Path s (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem smul [NormedSpace ℝ E] (hu : Path s u) (a : ℝ) : Path s (a • u) := by
  obtain ⟨b,hb,he⟩ := hu.continuous
  exact ⟨hu.mem.const_smul a,_,hb.const_smul a,fun t =>
    (Lp.coeFn_smul a _).trans ((he t).const_smul a)⟩

theorem zero (s : ℝ) (E : Type*) [NormedAddCommGroup E] :
    Path s (0 : PlaneEvent → E) :=
  ⟨MemLp.zero,fun _ => 0,continuous_const,fun _ => Lp.coeFn_zero _ _ _⟩

theorem of_eq (hu : Path s u) (hb : u =ᵐ[slab s] v)
    (he : ∀ t : Time s, (fun x => u (t,x)) =ᵐ[volume] fun x => v (t,x)) : Path s v := by
  obtain ⟨a,ha,ha'⟩ := hu.continuous
  exact ⟨hu.mem.ae_eq hb,a,ha,fun t => (ha' t).trans (he t)⟩

theorem congr_rays (hu : Path s u)
    (he : ∀ᵐ x ∂volume, ∀ t : Time s, u (t,x) = v (t,x)) : Path s v := by
  refine hu.of_eq ?_ (fun t => he.mono fun _ h => h t)
  filter_upwards [RaySup.mem_strip s,Measure.quasiMeasurePreserving_snd.ae he] with z hz hx
  exact hx ⟨z.1,hz.1⟩

theorem congr (hu : Path s u) (hm : AEStronglyMeasurable v (slab s))
    (he : ∀ t : Time s, (fun x => u (t,x)) =ᵐ[volume] fun x => v (t,x)) : Path s v := by
  have hh : Sharp.tx s 2 2 u = Sharp.tx s 2 2 v := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact eLpNorm_congr_ae (he ⟨t,ht⟩)
  rw [Sharp.tx_two hu.mem.1,Sharp.tx_two hm] at hh
  obtain ⟨a,ha,ha'⟩ := hu.continuous
  exact ⟨⟨hm,hh.symm.trans_lt hu.mem.2⟩,a,ha,fun t => (ha' t).trans (he t)⟩

end Path
end Curvature.Optical.Bootstrap.Joint
