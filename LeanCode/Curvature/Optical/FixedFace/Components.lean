import Curvature.Optical.Cylinder.Twisted.Pointwise
import Curvature.Optical.FixedFace.Setting
import Curvature.Optical.Lapse.Bounds.Traces

/-!
# The components of the data on the manifold with time faces

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`. The connection matrices, the second
form, the acceleration, the frame derivatives and the leaf Hessian of the lapse of the connection
setting on `[0,S] × ℝ³` are the ones of the provisional data in Cartesian coordinates.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Connection (sign)
open Lapse.Framed (len)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ η : ℝ} (B : Lapse.Data S Λ η) (q : Carrier B)

theorem dι_e (i : Fin 4) : dι q ((setting B).e i q) = B.e i (incl q) := dι_frame B q i

/-- The connection matrices of the manifold are the ones of the slab. -/
theorem setting_Aform (v : TangentSpace A q) :
    (setting B).Aform q v = B.Aform (incl q) (dι q v) := by
  ext i j
  refine ((setting B).coord q _ i).trans ((congrArg (sign i * ·) ?_).trans
    (B.Aform_eq (mem_slab q) (dι q v) i j).symm)
  refine (metric_apply B q _ _).trans ?_
  rw [dι_e]
  exact congrArg (fun x => B.metric (incl q) x (B.e i (incl q)))
    (connection B (smooth_of (B.smooth_e j)) (fun q => dι_e B q j) q v)

theorem setting_A (μ : Fin 4) : (setting B).A μ q = B.A μ (incl q) := by
  rw [Connection.Setting.A,setting_Aform,dι_e]
  rfl

theorem setting_k (i j : Fin 3) : (setting B).k i j q = B.kk i j (incl q) := by
  refine (second B q _ _).trans ?_
  rw [Lapse.Framed.kk,B.k_pair,dι_e,dι_e,← B.e_succ (mem_slab q) i,← B.e_succ (mem_slab q) j]

theorem setting_a (i : Fin 3) : (setting B).a i q = B.aa i (incl q) := by
  rw [← ((setting B).boost_entries q i i).2.2.2.1,setting_A]
  rfl

/-- The differential of a function of the slab on the manifold. -/
theorem setting_deriv {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S))
    (v : TangentSpace A q) :
    mvfderiv A (f ∘ incl) q v = fderivWithin ℝ f (Lapse.slab S) (incl q) (dι q v) :=
  Product.restrict_deriv (P := product B) (F := f)
    ((hf _ (mem_slab q)).differentiableWithinAt (by simp)) v

theorem setting_d {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) (i : Fin 3) :
    (setting B).d (f ∘ incl) q i = B.ds f i (incl q) := by
  refine (setting_deriv B q hf _).trans ?_
  rw [dι_e]
  rfl

/-- The leaf Hessian of the lapse in the adapted frame. -/
theorem setting_hessian (i j : Fin 3) :
    (setting B).spatialHessian (lapse A (metric B) (clock B)) i j q =
      B.entry (B.hess B.n) i j (incl q) := by
  have hl : lapse A (metric B) (clock B) = B.n ∘ incl := funext (lapse_eq B)
  have hd : (fun p => (setting B).d (B.n ∘ incl) p j) = B.ds B.n j ∘ incl :=
    funext fun p => setting_d B p B.lapse_smooth j
  rw [Connection.Setting.spatialHessian,hl,hd,setting_d B q (B.ds_smooth B.lapse_smooth j),
    B.hess_entry B.lapse_smooth (mem_slab q)]
  refine congrArg (B.ds (B.ds B.n j) i (incl q) - ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [setting_d B q B.lapse_smooth]
  exact congrArg (· * _) (congrFun (congrFun (setting_A B q i.succ) l.succ) j.succ)

theorem setting_hessianSize :
    (setting B).hessianSize q = B.hessianLength B.n (incl q) := by
  refine Eq.trans ?_ ((congrFun (B.hessianLength_eq (f := B.n) (mem_slab q).1) (incl q).2).trans
    (B.hessian_len B.lapse_smooth (mem_slab q).1 (incl q).2)).symm
  rw [Connection.Setting.hessianSize,DivCurl.arrayNorm,Fintype.sum_prod_type]
  simp only [setting_hessian]

theorem setting_normSqK : (setting B).normSqK q =
    len (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2) (incl q) ^ 2 := by
  rw [Connection.Setting.normSqK,len,DivCurl.arrayNorm_sq,Fintype.sum_prod_type]
  simp only [setting_k]

theorem setting_normSqA : (setting B).normSqA q = len B.aa (incl q) ^ 2 := by
  rw [Connection.Setting.normSqA,len,DivCurl.arrayNorm_sq]
  simp only [setting_a]

end Curvature.Optical.FixedFace
