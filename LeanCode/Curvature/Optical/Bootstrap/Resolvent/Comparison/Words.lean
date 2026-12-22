import Curvature.Optical.Massive.EnergySpace.Post
import Curvature.Optical.Massive.Data.Basic

/-!
# Reading real scalar pairs and differentiated lists

For `st:fd112-2:resolvent` a scalar pair has two rank-zero
summands. A gradient has the derivative slot first. Both changes
of notation preserve the entire flat energy, including the trace
in the real half-order Fourier space.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X slab RealEnergy)
open Sharp.Frame (ListSpace Word)
open Sharp.Euclidean (energy energy_of_ae energy_finite_iff realSize realSize_sq
  component component_ae)
open Massive (Ambient)
open Massive.EnergySpace (post post_value)
open Sobolev (L2Class Gradient)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def gradientWords (r : ℕ) : Gradient 2 (ListSpace r) ≃ₗᵢ[ℝ] ListSpace (r+1) where
  toFun g := WithLp.toLp 2 fun w => g (w 0) (Fin.tail w)
  invFun v := WithLp.toLp 2 fun i => WithLp.toLp 2 fun w => v (Fin.cons i w)
  left_inv g := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro w
    change g ((Fin.cons i w : Word (r+1)) 0) (Fin.tail (Fin.cons i w : Word (r+1))) = _
    rw [Fin.cons_zero,Fin.tail_cons]
  right_inv v := PiLp.ext fun w => congrArg (fun a => v a) (Fin.cons_self_tail w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' g := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,← (Fin.consEquiv (fun _ : Fin (r+1) => Fin 2)).sum_comp,
      Fintype.sum_prod_type,Sobolev.gradient_norm_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun w _ => ?_
    change ‖g ((Fin.cons i w : Word (r+1)) 0) (Fin.tail (Fin.cons i w : Word (r+1)))‖^2 = _
    rw [Fin.cons_zero,Fin.tail_cons]

theorem gradientWords_apply {r : ℕ} (g : Gradient 2 (ListSpace r)) (i : Fin 2) (w : Word r) :
    gradientWords r g (Fin.cons i w) = g i w := by
  change g ((Fin.cons i w : Word (r+1)) 0) (Fin.tail (Fin.cons i w : Word (r+1))) = _
  rw [Fin.cons_zero,Fin.tail_cons]

abbrev PairList := Ambient (fun _ : Fin 2 => 0) (fun _ => 0)

def pairWords : X ≃ₗᵢ[ℝ] PairList where
  toFun z := WithLp.toLp 2 fun i => WithLp.toLp 2 fun _ => z i
  invFun v := WithLp.toLp 2 fun i => v i Fin.elim0
  left_inv _ := rfl
  right_inv v := PiLp.ext fun i => PiLp.ext fun w =>
    congrArg (fun a => v i a) (Subsingleton.elim Fin.elim0 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ z]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(WithLp.toLp 2 (fun _ : Word 0 => z i) : ListSpace 0)‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]

theorem pairWords_apply (z : X) (i : Fin 2) (w : Word 0) : pairWords z i w = z i := rfl

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : V ≃ₗᵢ[ℝ] W) {s : ℝ}

local notation "L" => T.toContinuousLinearEquiv.toContinuousLinearMap

theorem realSize_isometry (a : ℝ) (u : L2Class 2 V) :
    realSize a ((L).compLpL 2 volume u) = realSize a u := by
  let b := stdOrthonormalBasis ℝ V
  apply ENNReal.rpow_left_injective (show (2:ℝ) ≠ 0 by norm_num)
  simp only [ENNReal.rpow_two]
  rw [realSize_sq (b.map T),realSize_sq b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : component (b.map T) i ((L).compLpL 2 volume u) = component b i u := by
    apply Lp.ext
    filter_upwards [component_ae (b.map T) i ((L).compLpL 2 volume u),component_ae b i u,
      (L).coeFn_compLpL u] with x hx hy hh
    rw [hx,hy,hh]
    change (b.repr (T.symm (T (u x))) i : ℂ) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [he]

theorem post_size (u : RealEnergy s V) : (post L u).size = u.size := by
  have hv : eLpNorm (post L u).v 2 (slab s) = eLpNorm u.v 2 (slab s) :=
    eLpNorm_congr_norm_ae (.of_forall fun z => T.norm_map (u.v z))
  have ht : eLpNorm (post L u).dt 2 (slab s) = eLpNorm u.dt 2 (slab s) :=
    eLpNorm_congr_norm_ae (.of_forall fun z => T.norm_map (u.dt z))
  have hg : eLpNorm (post L u).dx 2 (slab s) = eLpNorm u.dx 2 (slab s) := by
    refine eLpNorm_congr_norm_ae (.of_forall fun z => ?_)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ (2:ℕ)) (T.norm_map (u.dx z i))
  rw [RealEnergy.size,RealEnergy.size,post_value L u (left_mem_Icc.mpr u.pos.le),
    realSize_isometry,ht,hg,hv]

private theorem isometry_le (u : ℝ × X → V) : energy s (T ∘ u) ≤ energy s u := by
  rcases eq_or_lt_of_le (le_top : energy s u ≤ ⊤) with h | h
  · rw [h]; exact le_top
  obtain ⟨v,hv⟩ := (energy_finite_iff u).mp h
  rw [energy_of_ae hv,energy_of_ae (u := post L v) (hv.fun_comp T),post_size]

theorem energy_isometry (u : ℝ × X → V) : energy s (T ∘ u) = energy s u := by
  refine le_antisymm (isometry_le T u) ?_
  have he : T.symm ∘ T ∘ u = u := funext fun _ => T.symm_apply_apply _
  exact (congrArg (energy s) he.symm).trans_le (isometry_le T.symm (T ∘ u))

end Curvature.Optical.Bootstrap.Resolvent
