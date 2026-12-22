import Curvature.Optical.Massive.Blocks.First
import Curvature.Optical.Massive.FaceTraces.Matrix
import Curvature.Heat.Plane.Fibre
import Curvature.Sobolev.RealInteger

/-!
# Real scalar entries of a complex first block

For step 4 of `st:fd113-1:graph-pair`, express the scalar slot in
the orthonormal coordinates used by the real Sobolev space. Apply its
contractive projection by reflected conjugation. At every nonnegative
order this gives the pointwise real part in the original coordinates.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X)
open Massive (W₁ ScalarPair Covector)
open Sobolev (L2Class Hs Complexified embedL2_ae)
open Sobolev.Complexified (realPart ofPair conjugate)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

private def inBasis : ScalarPair →ₗᵢ[ℂ] Complexified X where
  toFun v := ofPair (WithLp.toLp 2 fun i => (v i).re : X) (WithLp.toLp 2 fun i => (v i).im)
  map_add' v w := by
    rw [Heat.Plane.Fibre.add_pair]
    apply congrArg₂ ofPair <;> apply PiLp.ext <;> intro i <;> rfl
  map_smul' c v := by
    rw [RingHom.id_apply,Heat.Plane.Fibre.smul_pair]
    apply congrArg₂ ofPair <;> apply PiLp.ext <;> intro i <;> rfl
  norm_map' v := by
    change ‖ofPair (WithLp.toLp 2 fun i => (v i).re : X) (WithLp.toLp 2 fun i => (v i).im)‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complexified.norm_ofPair_sq,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(v i).re‖ ^ 2 + ‖(v i).im‖ ^ 2 = ‖v i‖ ^ 2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply,sq,sq]

private def complexPair : W₁ →L[ℂ] Complexified X :=
  inBasis.toContinuousLinearMap.comp (WithLp.fstL 2 ℂ ScalarPair Covector)

private theorem complexPair_le : ‖complexPair‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖inBasis u.ofLp.1‖ ≤ _
  rw [LinearIsometry.norm_map,one_mul]
  exact WithLp.norm_fst_le _ u

def realPair : W₁ →L[ℝ] X := (realPart X).comp (complexPair.restrictScalars ℝ)

theorem realPair_apply (u : W₁) (i : Fin 2) : realPair u i = (u.ofLp.1 i).re := by
  change realPart X (ofPair (WithLp.toLp 2 fun j => (u.ofLp.1 j).re)
    (WithLp.toLp 2 fun j => (u.ofLp.1 j).im)) i = _
  rw [Complexified.realPart_ofPair]

theorem realPair_le (u : W₁) : ‖realPair u‖ ≤ ‖u‖ :=
  (Complexified.norm_realPart_le (complexPair u)).trans
    ((complexPair.le_of_opNorm_le complexPair_le u).trans_eq (one_mul _))

def realL2 : L2Class 2 W₁ →L[ℝ] L2Class 2 X := realPair.compLpL 2 volume

theorem realL2_ae (z : L2Class 2 W₁) : ⇑(realL2 z) =ᵐ[volume] fun x => realPair (z x) :=
  realPair.coeFn_compLpL z

theorem realL2_le (z : L2Class 2 W₁) : ‖realL2 z‖ ≤ ‖z‖ :=
  Lp.norm_le_norm_of_ae_le ((realL2_ae z).mono fun x hx => hx.symm ▸ realPair_le (z x))

theorem realL2_four (z : L2Class 2 W₁) :
    eLpNorm (realL2 z) 4 volume ≤ eLpNorm z 4 volume :=
  eLpNorm_mono_ae ((realL2_ae z).mono fun x hx => hx.symm ▸ realPair_le (z x))

def realHs (a : ℝ) : Hs a 2 W₁ →L[ℝ] Hs.realSpace a 2 X :=
  ((Hs.projectReal X).codRestrict _ Hs.projectReal_mem).comp
    ((Massive.Flat.matrix a complexPair).restrictScalars ℝ)

theorem realHs_le (a : ℝ) (u : Hs a 2 W₁) : ‖realHs a u‖ ≤ ‖u‖ :=
  (Hs.norm_projectReal_le (Massive.Flat.matrix a complexPair u)).trans
    ((Massive.Flat.matrix_bound complexPair u).trans
      (mul_le_of_le_one_left (norm_nonneg u) complexPair_le))

private theorem project_physical {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 (Complexified X)) :
    ⇑(Hs.physical ha (Hs.projectReal X u)) =ᵐ[volume] fun x =>
      Complexified.embed (realPart X (Hs.physical ha u x)) := by
  rw [Hs.projectReal_apply,ContinuousLinearMap.map_smul_of_tower,map_add,Hs.physical_reflectStar]
  let z := Hs.physical ha u
  let w := (conjugate X).toContinuousLinearMap.compLpL 2 volume z
  filter_upwards [Lp.coeFn_smul ((2 : ℝ)⁻¹) (z+w),Lp.coeFn_add z w,
    (conjugate X).toContinuousLinearMap.coeFn_compLpL z] with x hx hy hw
  change ((2:ℝ)⁻¹ • (z+w) : L2Class 2 (Complexified X)) x =
    Complexified.embed (realPart X (z x))
  rw [hx,Pi.smul_apply,hy,Pi.add_apply,Complexified.realPart_eq_average]
  exact congrArg (fun y => (2:ℝ)⁻¹ • (z x + y)) hw

theorem realHs_physical {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 W₁) :
    Hs.realPhysical ha (realHs a u) = realL2 (Hs.physical ha u) := by
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical]
  apply Lp.ext
  refine (project_physical ha (Massive.Flat.matrix a complexPair u)).trans ?_
  rw [Massive.FaceTraces.matrix_physical]
  filter_upwards [complexPair.coeFn_compLpL (Hs.physical ha u),
    embedL2_ae (realL2 (Hs.physical ha u)),realL2_ae (Hs.physical ha u)] with x hx he hr
  rw [hx,he,hr]
  rfl

end Curvature.Optical.Bootstrap.GraphPair
