import Curvature.Parabolic.Coefficients.Forcing
import Curvature.Parabolic.Coefficients.Smallness
import Curvature.Parabolic.Coefficients.Jets

/-!
# Uniform coefficient bounds on the energy ball

For `sc:parabolic:geometric-reduction` the Sobolev difference estimate
uses the path at order five. Its pointwise counterpart gains a factor
of the square root of the time by using the vanishing trace instead.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero)
open Composition (X Z arrayConstant arrayConstant_one)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
attribute [local instance 2000] HeatInverse.normedZero
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 140000

@[implicit_reducible] def normedCorrection {T : ℝ} (hT : 0 < T) :
    NormedSpace ℝ (realZero hT 4 2) :=
  HeatInverse.normedZero hT (realLower (by norm_num : (4:ℝ) ≤ 4+1) 2 ℝ)
    (realLower (by norm_num : (4:ℝ)+1 ≤ 4+2) 2 ℝ)

theorem slope_le (q : Z) : ‖slope q‖ ≤ ‖q‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ (n := 2)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem slope_add (q p : Z) : slope (q+p) = slope q + slope p := rfl

theorem CS_le_CE : CS ≤ CE := by
  refine le_trans ?_ (le_max_left (CEm 4) _)
  rw [CEm]
  exact le_mul_of_one_le_left CS_pos.le
    (by exact_mod_cast (show 1 ≤ (4:ℕ).choose 2 by decide))

private theorem subtract {T : ℝ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] C(Times T,F)) (L : F →L[ℝ] G) (v : F) (w w' : E) (t : Times T) :
    L (v + P w t) - L (v + P w' t) = L (P (w-w') t) := by
  rw [← map_sub,add_sub_add_left_eq_sub,map_sub P,ContinuousMap.sub_apply]

private theorem jet_sub {T : ℝ} {hT : 0 < T} (v : H 6)
    (w w' : realZero hT 4 2) (t : Times T) :
    Q (trace5 v + path5 (hT := hT) w t) - Q (trace5 v + path5 (hT := hT) w' t) =
      Q (path5 (hT := hT) (w-w') t) :=
  @subtract T (realZero hT 4 2) (H 5) (H4 Z) _ (normedCorrection hT) _ _ _ _
    (path5 (hT := hT)) Q (trace5 v) w w' t

private theorem scalar_jet (v u : H 5) (x : X) :
    ‖slope (rep (Q (v+u)) x)‖ ≤ ‖slope (rep (Q v) x)‖ + ‖rep (Q u) x‖ := by
  rw [map_add,Product.add,slope_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (slope_le _))

private theorem eval_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u v : H4 E) (x : X) :
    rep (u-v) x = rep u x - rep v x :=
  map_sub (Composition.eval x) u v

namespace Bounds

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r K η G T : ℝ}
    {v : H 6} {hT : 0 < T} {w w' : realZero hT 4 2} (h : Bounds a b y₀ r v K η G)
    (ht : T ≤ Tstar (arrayConstant Five) K r η G)

local notation "L" => Λ (arrayConstant Five) K r G

include h in
theorem K_nonneg : 0 ≤ K := (norm_nonneg _).trans h.hK

include h in
theorem L_nonneg : 0 ≤ L := Λ_nonneg (arrayConstant_one Five) _ h.pos h.hG

include h in
theorem path_bound (hw : ‖w‖ ≤ 1) (t : Times T) :
    ‖trace5 v + path5 (hT := hT) w t‖ ≤ R K :=
  (norm_add_le _ _).trans (add_le_add ((realLower_norm (by norm_num : (5:ℝ) ≤ 6) v).trans h.hK)
    ((path5_bound w t).trans hw))

include h in
theorem Q_bound (hw : ‖w‖ ≤ 1) (t : Times T) :
    ‖Q (trace5 v + path5 (hT := hT) w t)‖ ≤ R K :=
  (jetOf_bound (by norm_num : (4:ℝ)+1 ≤ 5) _).trans (h.path_bound hw t)

include h in
theorem Q_sup (hw : ‖w‖ ≤ 1) (t : Times T) (x : X) :
    ‖rep (Q (trace5 v + path5 (hT := hT) w t)) x‖ ≤ ρ K :=
  (Q_bound_low _ x).trans (mul_le_mul_of_nonneg_left
    ((realLower_norm (by norm_num : (4:ℝ) ≤ 5) _).trans (h.path_bound hw t)) CS_pos.le)

include h ht

theorem lift_bound (hw : ‖w‖ ≤ 1) :
    ‖Lp.const 2 (μ T) v + lift6 (hT := hT) w‖ ≤ R K := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ((lift6_bound w).trans hw))
  rw [const_norm hT]
  exact (mul_le_of_le_one_left (norm_nonneg v)
    (Real.sqrt_le_one.mpr (le_Tstar.mp ht).1)).trans h.hK

theorem pair_bound (hw : ‖w‖ ≤ 1) (t : Times T) :
    ‖h.toData.pairPath v w t‖ ≤ L := by
  refine (congrArg norm (h.toData.pairPath_apply v w t)).trans_le ?_
  exact h.toData.estimate (t := t) h.toData.exterior_point.choose_spec
    ⟨t.property.1,t.property.2.trans (le_Tstar.mp ht).1⟩ h.K_nonneg h.hG h.hΓ
    (h.Q_sup hw t) (h.Q_bound hw t)

theorem pair_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (t : Times T) :
    ‖h.toData.pairPath v w t - h.toData.pairPath v w' t‖ ≤ L * ‖w-w'‖ := by
  refine (congrArg norm (congrArg₂ (· - ·)
    (h.toData.pairPath_apply v w t) (h.toData.pairPath_apply v w' t))).trans_le ?_
  refine (h.toData.difference (t := t) h.toData.exterior_point.choose_spec
    ⟨t.property.1,t.property.2.trans (le_Tstar.mp ht).1⟩ h.K_nonneg h.hG h.hΓ
    (h.Q_sup hw t) (h.Q_bound hw t) (h.Q_sup hw' t) (h.Q_bound hw' t)).trans
    (mul_le_mul_of_nonneg_left ?_ h.L_nonneg)
  refine (congrArg norm (jet_sub v w w' t)).trans_le ?_
  exact (jetOf_bound (by norm_num : (4:ℝ)+1 ≤ 5) _).trans (path5_bound (w-w') t)

theorem matrix_bound (hw : ‖w‖ ≤ 1) (t : Times T) :
    ‖h.toData.aPath v w t‖ ≤ L := by
  refine (congrArg norm (h.toData.aPath_eq v w t)).trans_le ?_
  exact (matrixH_le (h.toData.pairPath v w t)).trans (h.pair_bound ht hw t)

theorem scalar_bound (hw : ‖w‖ ≤ 1) (t : Times T) :
    ‖h.toData.bPath v w t‖ ≤ L := by
  refine (congrArg norm (h.toData.bPath_eq v w t)).trans_le ?_
  exact (scalarH_le (h.toData.pairPath v w t)).trans (h.pair_bound ht hw t)

theorem matrix_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (t : Times T) :
    ‖(h.toData.aPath v w - h.toData.aPath v w') t‖ ≤ L * ‖w-w'‖ := by
  have he := (congrArg₂ (· - ·) (h.toData.aPath_eq v w t)
    (h.toData.aPath_eq v w' t)).trans (map_sub matrixH _ _).symm
  exact (congrArg norm he).trans_le ((matrixH_le _).trans (h.pair_difference ht hw hw' t))

theorem scalar_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (t : Times T) :
    ‖(h.toData.bPath v w - h.toData.bPath v w') t‖ ≤ L * ‖w-w'‖ := by
  have he := (congrArg₂ (· - ·) (h.toData.bPath_eq v w t)
    (h.toData.bPath_eq v w' t)).trans (map_sub scalarH _ _).symm
  exact (congrArg norm he).trans_le ((scalarH_le _).trans (h.pair_difference ht hw hw' t))

theorem slope_bound (hw : ‖w‖ ≤ 1) (t : Times T) (x : X) :
    ‖slope (rep (Q (trace5 v + path5 (hT := hT) w t)) x)‖ ≤ 2 * η := by
  refine le_trans ?_ (two_mul η).ge
  refine (scalar_jet _ _ x).trans (add_le_add (h.hslope x) ?_)
  refine (Q_small w t x).trans ?_
  exact (mul_le_of_le_one_right (mul_nonneg CS_pos.le (Real.sqrt_nonneg _)) hw).trans
    ((mul_le_mul_of_nonneg_right CS_le_CE (Real.sqrt_nonneg _)).trans (slope_small h.hη ht))

theorem matrix_sup (hw : ‖w‖ ≤ 1) (t : Times T) (x : X) :
    ‖rep (h.toData.aPath v w t) x‖ ≤ δ₀ := by
  refine (congrArg norm (h.toData.aPath_apply v w t x)).trans_le ?_
  exact h.hmat _ _ _ (h.slope_bound ht hw t x)

theorem matrix_sup_difference (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (t : Times T) (x : X) :
    ‖rep ((h.toData.aPath v w - h.toData.aPath v w') t) x‖ ≤ G * (CS * √T * ‖w-w'‖) := by
  have he := (eval_sub (h.toData.aPath v w t) (h.toData.aPath v w' t) x).trans
    (congrArg₂ (· - ·) (h.toData.aPath_apply v w t x) (h.toData.aPath_apply v w' t x))
  refine (congrArg norm he).trans_le ?_
  refine (h.toData.jet_difference (t := t) ⟨t.property.1,t.property.2.trans (le_Tstar.mp ht).1⟩ x
    (h.Q_sup hw t x) (h.Q_sup hw' t x)).trans
    (mul_le_mul (ENNReal.toReal_le_of_le_ofReal h.hG h.hΓ) ?_ (norm_nonneg _) h.hG)
  have hq := jet_sub v w w' t
  exact (congrArg norm ((eval_sub _ _ x).symm.trans (congrArg (Composition.eval x) hq))).trans_le
    (Q_small (w-w') t x)

end Bounds
end Curvature.Parabolic.Coefficients
