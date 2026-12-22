import Curvature.Optical.Bootstrap.Resolvent.Result
import Curvature.Optical.Bootstrap.Resolvent.Bulk
import Curvature.Optical.Bootstrap.Resolvent.Products.Lapse

/-!
# Real operators on the unweighted slab

For `st:fd112-2:shear` and `st:fd112-2:torsion` keep the same map
on product classes for the two norms. The lapse is evaluated on
the given face, while its bound is uniform over the family.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.FaceTraces.Inputs (grad)
open Massive.Besov (Bulk)
open Sobolev (Gradient HasWeakDeriv)
open Heat (Profiles)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {D : Massive.Block W} (S : Summand r Z D)

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {V Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {B L : ℝ} {T : Slab s Z →L[ℝ] Slab s Y} {U : Slab s V →L[ℝ] Slab s Z}

theorem Operator.bounded {S : Summand r Z D} {T : Slab s Z →L[ℝ] Slab s Gᵣ}
    (ht : Operator S C s B T) : Bounded C s B T :=
  ⟨ht.bound,ht.fourier⟩

namespace Bounded

theorem mono (ht : Bounded C s B T) (hb : B ≤ L) : Bounded C s L T :=
  ⟨ht.bound.trans hb, fun u =>
    (ht.fourier u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)⟩

theorem comp (ht : Bounded C s B T) (hu : Bounded C s L U) :
    Bounded C s (B * L) (T.comp U) := by
  have hn := (norm_nonneg T).trans ht.bound
  refine ⟨(T.opNorm_comp_le U).trans (mul_le_mul ht.bound hu.bound (norm_nonneg _) hn),fun f => ?_⟩
  rw [ContinuousLinearMap.comp_apply,ENNReal.ofReal_mul hn,mul_assoc]
  exact (ht.fourier _).trans (mul_le_mul_right (hu.fourier _) _)

theorem add {T' : Slab s Z →L[ℝ] Slab s Y} (ht : Bounded C s B T) (hu : Bounded C s L T') :
    Bounded C s (B + L) (T + T') := by
  refine ⟨(norm_add_le T T').trans (add_le_add ht.bound hu.bound),fun f => ?_⟩
  rw [add_apply,mixed_congr C (Lp.coeFn_add _ _),ENNReal.ofReal_add
    ((norm_nonneg T).trans ht.bound) ((norm_nonneg T').trans hu.bound),add_mul]
  exact (mixed_add _ _ _ _).trans (add_le_add (ht.fourier _) (hu.fourier _))

theorem map (C : Cutoff) (s : ℝ) (J : Z →L[ℝ] Y) :
    Bounded C s ‖J‖ (J.compLpL 2 _) :=
  ⟨J.norm_compLpL_le,fun f => (mixed_congr C (J.coeFn_compLpL f)).trans_le
    (mixed_map C s J f)⟩

end Bounded

private theorem lapsed_bound (u : Slab s V) : ‖lapsed A u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lapsed_ae A u,RaySup.mem_strip s] with x hx hr
  rw [hx,norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (A.lapse_value hr).1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.lapse_value hr).2

def lapse (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Slab s V →L[ℝ] Slab s V := by
  let L : Slab s V →ₗ[ℝ] Slab s V := {
    toFun := lapsed A
    map_add' u v := by
      apply Lp.ext
      refine (lapsed_ae A _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      filter_upwards [Lp.coeFn_add u v,lapsed_ae A u,lapsed_ae A v] with x hx hu hv
      simp only [hx,Pi.add_apply,hu,hv,smul_add]
    map_smul' c u := by
      apply Lp.ext
      refine (lapsed_ae A _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
      filter_upwards [Lp.coeFn_smul c u,lapsed_ae A u] with x hx hu
      simp only [hx,Pi.smul_apply,hu,RingHom.id_apply,smul_comm c] }
  refine L.mkContinuous 1 fun u => ?_
  exact lapsed_bound A u

theorem lapse_ae (u : Slab s V) :
    ⇑(lapse A V u) =ᵐ[slab s] fun x => A.setting.n x • u x := lapsed_ae A u

theorem lapse_norm (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ‖lapse A V‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (lapsed_bound A)

theorem lapse_mixed (u : Slab s V) :
    mixed C s (lapse A V u) ≤ ENNReal.ofReal (lapseCost K₀) * mixed C s u :=
  (mixed_congr C (lapse_ae A u)).trans_le (mixed_lapse A u)

theorem lapse_bounded (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Bounded C s (max 1 (lapseCost K₀)) (lapse A V) :=
  ⟨(lapse_norm A V).trans (le_max_left _ _),fun u => (lapse_mixed A u).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩

end Curvature.Optical.Bootstrap.Resolvent
