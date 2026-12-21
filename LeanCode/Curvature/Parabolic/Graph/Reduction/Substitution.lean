import Curvature.Parabolic.Graph.Reduction.Uniform
import Curvature.Parabolic.Composition.Array

/-!
# Smooth joint substitution on a fixed exterior disk

The ball of shifts has radius one. Enlarging the common exterior
radius by one allows a single substitution map on all the parameters.
At the zero jet the exterior constant vanishes exactly.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction.Family

open Sobolev (Domain Hs axis)
open Sobolev.Product (H4)
open Composition (Z)
open Coefficients (Five slice pack)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (F : Family d)

def outside : Plane := (F.r+2) • axis (0 : Fin 2)

theorem outside_mem : F.r+1 < ‖F.outside - 0‖ := by
  rw [outside,sub_zero,norm_smul,Real.norm_of_nonneg (by linarith [F.r_pos] : 0 ≤ F.r+2)]
  simp [axis]

theorem outside_shift {p : Domain d × Plane} (hp : p ∈ F.P)
    {y : Plane} (hy : F.r+1 < ‖y - 0‖) : F.r < ‖y - -p.2‖ := by
  have hh : ‖p.2‖ < 1 := by simpa [mem_ball] using hp.2
  rw [sub_zero] at hy
  have ht := norm_sub_norm_le y (-p.2)
  rw [norm_neg] at ht
  linarith

def pair (q : (Domain d × Plane) × ℝ) :=
  slice (F.A q.1) (F.B q.1) q.2

private def grouped (w : ((Domain d × Plane) × ℝ) × Plane × Z) :=
  (w.1.1,w.1.2,w.2)

private theorem grouped_smooth :
    ContDiff ℝ ∞ (grouped (d := d)) :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)

private theorem grouped_maps :
    MapsTo grouped ((F.P ×ˢ univ) ×ˢ univ) (F.P ×ˢ univ) := fun _ h => ⟨h.1.1,trivial⟩

private theorem packed_smooth :
    ContDiffOn ℝ ∞ (pack ∘ fun w => (Function.uncurry F.A w,Function.uncurry F.B w))
      (F.P ×ˢ univ) :=
  pack.contDiff.comp_contDiffOn (F.A_smooth.prodMk F.B_smooth)

theorem pair_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry F.pair) ((F.P ×ˢ univ) ×ˢ univ) :=
  (F.packed_smooth.comp grouped_smooth.contDiffOn F.grouped_maps).congr (fun _ _ => rfl)

theorem vectorParam : Composition.VectorParam F.pair (F.P ×ˢ univ) 0 F.outside (F.r+1) := by
  refine ⟨F.open_P.prod isOpen_univ,F.pair_smooth,?_,by linarith [F.r_pos],F.outside_mem⟩
  intro q hq y hy z
  have he := (F.data_at hq.1).exterior q.2 y z q.2 F.outside z
    (F.outside_shift hq.1 hy) (F.outside_shift hq.1 F.outside_mem) rfl
  exact congrArg pack (Prod.ext he.1 he.2)

def subst : (((Domain d × Plane) × ℝ) × H4 Z) → H4 (EuclideanSpace ℝ Five) :=
  F.vectorParam.value

theorem subst_smooth : ContDiffOn ℝ ∞ F.subst ((F.P ×ˢ univ) ×ˢ univ) :=
  F.vectorParam.contDiff

theorem subst_apply {p : Domain d × Plane} (hp : p ∈ F.P) (t : ℝ) (q : H4 Z) (x : Plane) :
    rep (F.subst ((p,t),q)) x = slice (F.A p) (F.B p) t (x,rep q x) := by
  have hz := (F.data_at hp).zero t F.outside 0 (F.outside_shift hp F.outside_mem) rfl
  have he : F.pair (p,t) (F.outside,0) = 0 := by
    change pack (F.A p (t,F.outside,0),F.B p (t,F.outside,0)) = 0
    rw [hz.1,hz.2]
    exact map_zero pack
  rw [subst,F.vectorParam.value_apply ⟨hp,trivial⟩]
  exact (congrArg (_ - ·) he).trans (sub_zero _)

end Curvature.Parabolic.Graph.Reduction.Family
