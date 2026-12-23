import Curvature.Optical.Lapse.Potential.Arrays
import Curvature.ProductSlab.Norms
import Curvature.ProductSlab.Sources.Mixed
import Curvature.Recovery.AtomData.Pulled
import Curvature.Recovery.Entry.Basic
import Curvature.Strategy.Framed.Product

/-!
# The slice norms of the wave product in the framed arrays

For `st:fd180-2:remainder` and `st:fd180-2:screens`. The connection setting of the wave product on
a window is the one of the framed product. So the lengths `|∇²f|`, `|d²f|`, `|df|` and `|dTf|` of
a smooth scalar on the wave product are the lengths of its arrays in the adapted frame, and the
norms of the slices of a window are the leaf norms of these arrays.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Angular (Space)
open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Framed (len)
open NormalizedPhase.Interval
open ProductSlab (Window gradLen hessLen secondLen)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

namespace Framed

variable {s : ℝ} {B : Framed s} {hm : B.Maximal} {u : ChartPoint → ℝ}
  (hu : ContDiffOn ℝ ∞ u (slab s)) (q : B.times × Space)
include hu

/-- The entries of the slice Hessian of the setting are the ones of the leaf Hessian. -/
theorem setting_hess (i j : Fin 3) : (setting hm).spatialHessian (u ∘ incl) i j q =
    B.hessArray u (i,j) (incl q) := by
  have h (i : Fin 3) : (fun p => (setting hm).d (u ∘ incl) p i) = B.ds u i ∘ incl :=
    funext fun p => setting_ds p hu i
  rw [Connection.Setting.spatialHessian,h,setting_ds q (B.ds_smooth hu j)]
  refine Eq.trans ?_ (B.hess_entry hu (incl_slab q) i j).symm
  refine congrArg (B.ds (B.ds u j) i (incl q) - ·) (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg₂ (· * ·) (congrFun (congrFun (setting_A (hm := hm) i.succ q) l.succ) j.succ)
    (setting_ds q hu l)

theorem setting_gradLen : gradLen (setting hm) (u ∘ incl) q = len (B.ds u) (incl q) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (setting_ds q hu i))

theorem setting_gradTime :
    gradLen (setting hm) ((setting hm).T (u ∘ incl)) q = len (B.ds (B.dT u)) (incl q) := by
  rw [setting_dT_fun hu]
  exact setting_gradLen (B.dT_smooth hu) q

theorem setting_hessLen : hessLen (setting hm) (u ∘ incl) q = len (B.hessArray u) (incl q) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· ^ 2) (setting_hess hu q i j)

theorem setting_secondLen :
    secondLen (setting hm) (u ∘ incl) q = len (B.d (B.ds u)) (incl q) := by
  have h (j : Fin 3) : (fun p => (setting hm).d (u ∘ incl) p j) = B.ds u j ∘ incl :=
    funext fun p => setting_ds p hu j
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  rw [h]
  exact setting_ds q (B.ds_smooth hu j) i

end Framed

namespace NormalData

variable {S m : ℝ} (D : NormalData S m) (W : Window S)

/-- The setting of the wave product on a window is the setting of the framed product. -/
theorem product_pulled :
    Recovery.AtomData.Pulled (D.product.setting W) D.setting (D.product.into W) where
  etale := D.product.etale W
  metric := rfl
  clock := rfl
  frame := D.product.setting_frame W

/-- The norm of a slice of a window is the one of the leaf. -/
theorem product_norm (p : ℝ≥0∞) (F : ChartPoint → ℝ) (t : W.J) :
    D.product.norm W p (F ∘ incl) t = eLpNorm (fun x => F (t,x)) p (D.leaf t) := by
  rw [ProductSlab.Framed.norm,D.product_measure]
  rfl

variable {W} {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) (t : W.J)
include hu

theorem product_gradNorm :
    D.product.gradNorm W (u ∘ incl : W.J × Space → ℝ) t = D.leafSize t 2 (D.ds u) := by
  have h := (D.product_pulled W).gradLen_map (Framed.setting_smooth (B := D.toFramed) hu)
  have he : gradLen (D.product.setting W) (u ∘ incl) = len (D.ds u) ∘ incl :=
    h.trans (funext fun q => Framed.setting_gradLen hu (D.product.into W q))
  rw [ProductSlab.Framed.gradNorm,ProductSlab.herm_gradLen_real,he]
  exact D.product_norm W 2 _ t

theorem product_gradTimeNorm :
    D.product.gradTimeNorm W (u ∘ incl : W.J × Space → ℝ) t =
      D.leafSize t 2 (D.ds (D.dT u)) := by
  have hs := Framed.setting_smooth (B := D.toFramed) hu
  have hT := (D.product_pulled W).T_map hs
  have h := (D.product_pulled W).gradLen_map (ProductSlab.smooth_T D.setting hs)
  have he : gradLen (D.product.setting W) ((D.product.setting W).T (u ∘ incl)) =
      len (D.ds (D.dT u)) ∘ incl :=
    ((congrArg (gradLen (D.product.setting W)) hT).trans h).trans
      (funext fun q => Framed.setting_gradTime hu (D.product.into W q))
  rw [ProductSlab.Framed.gradTimeNorm,ProductSlab.herm_gradT_real,he]
  exact D.product_norm W 2 _ t

theorem product_hessNorm :
    D.product.hessNorm W (u ∘ incl : W.J × Space → ℝ) t = D.leafSize t 2 (D.hessArray u) := by
  have h := (D.product_pulled W).hessLen_map (Framed.setting_smooth (B := D.toFramed) hu)
  have he : hessLen (D.product.setting W) (u ∘ incl) = len (D.hessArray u) ∘ incl :=
    h.trans (funext fun q => Framed.setting_hessLen hu (D.product.into W q))
  rw [ProductSlab.Framed.hessNorm,ProductSlab.herm_hessLen_real,he]
  exact D.product_norm W 2 _ t

theorem product_secondNorm :
    D.product.secondNorm W (u ∘ incl : W.J × Space → ℝ) t = D.leafSize t 2 (D.d (D.ds u)) := by
  have h := (D.product_pulled W).secondLen_map (Framed.setting_smooth (B := D.toFramed) hu)
  have he : secondLen (D.product.setting W) (u ∘ incl) = len (D.d (D.ds u)) ∘ incl :=
    h.trans (funext fun q => Framed.setting_secondLen hu (D.product.into W q))
  rw [ProductSlab.Framed.secondNorm,ProductSlab.herm_secondLen_real,he]
  exact D.product_norm W 2 _ t

omit hu t in
/-- The normal derivative on a window of the wave product. -/
theorem product_T (hu : ContDiffOn ℝ ∞ u (slab S)) (q : W.J × Space) :
    (D.product.setting W).T (u ∘ incl) q = D.dT u (incl q) :=
  (congrFun ((D.product_pulled W).T_map (Framed.setting_smooth (B := D.toFramed) hu)) q).trans
    (Framed.setting_dT (hm := D.maximal) (D.product.into W q) hu)

end NormalData

end Curvature.Optical.Lapse
