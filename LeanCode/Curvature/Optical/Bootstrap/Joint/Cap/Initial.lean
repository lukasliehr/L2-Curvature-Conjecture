import Curvature.Optical.Bootstrap.Joint.Cap.Leaf
import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.Arrays.Time.Commute

/-!
# Initial Fourier sums for the coupled trace and mass rows

For step 4 of `st:fd112-2:mass` read the cap in the prescribed
parallel frame. The mass has just one real entry and admits the
same estimate when written as a scalar.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff realProject)
open Sharp.Frame (Leaf ListSpace Word)
open Heat (Profiles)
open Sobolev (L2Class)
open Planar.Bands (fixedRealFourier comparisonCost comparisonCost_ge_one)
open Blocks (coordinate)
open Fourier.ProductL2 (slice slice_of_ae coe_slice)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000

namespace Cap

def width (K₀ : ℝ) (p : Profiles) :=
  max (comparisonCost (traceCost K₀) 1 p) (comparisonCost (traceCost K₀) 0 p)

theorem width_one (K₀ : ℝ) (p : Profiles) : 1 ≤ width K₀ p :=
  le_max_of_le_left (comparisonCost_ge_one p (one_le_traceCost _) _)

theorem list_bound {r : ℕ} (F : Field r)
    (hf : coordinate p (Root.leaf (A.B.P₀ A.z)) F < ⊤) :
    ∃ v : L2Class 2 (ListSpace (0+r)), ⇑v =ᵐ[volume] A.planar.initialLeaf.list F ∧
      fixedRealFourier C v ≤ ENNReal.ofReal (comparisonCost (traceCost K₀) (0+r) p) *
        coordinate p (Root.leaf (A.B.P₀ A.z)) F := by
  let L := A.planar.initialLeaf
  have he := same_coordinate p L (Root.leaf (A.B.P₀ A.z)) A.cap_metric (funext A.initial) F
  rw [← he] at hf ⊢
  exact comparison p C L (A.coordinates.density 0 (left_mem_Icc.mpr A.duration.le)) F hf

def entry : ListSpace 0 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.elim0 : Word 0)

theorem entry_le : ‖entry‖ ≤ 1 :=
  entry.opNorm_le_bound zero_le_one fun _ => (PiLp.norm_apply_le _ _).trans_eq (one_mul _).symm

theorem scalar_entry (f : PlaneEvent → ℝ) (z : PlaneEvent) :
    entry (A.setting.list (scalarField f) z) = f z := by
  change A.setting.list (scalarField f) z Fin.elim0 = f z
  rw [Hodge.Setting.list,Sharp.Frame.components_apply,Tensor.scalar_component,
    scalarField,LinearEquiv.apply_symm_apply]

theorem entry_bound (C : Cutoff) (v : L2Class 2 (ListSpace 0)) :
    fixedRealFourier C (entry.compLpL 2 volume v) ≤ fixedRealFourier C v := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((Massive.Arrays.project_map_norm C entry i v).trans
    (mul_le_of_le_one_left (norm_nonneg _) entry_le))

end Cap

def capCost (K₀ : ℝ) (p : Profiles) := Cap.width K₀ p * |K₀|

theorem capCost_nonneg (K₀ : ℝ) (p : Profiles) : 0 ≤ capCost K₀ p :=
  mul_nonneg (zero_le_one.trans (Cap.width_one _ _)) (abs_nonneg _)

theorem initial_list :
    MemLp (fun x => A.setting.list A.w (0,x)) 2 volume ∧
    MemLp (fun x => A.setting.list (scalarField A.mass) (0,x)) 2 volume ∧
    fixedRealFourier C (slice volume (A.setting.list A.w) 0) +
      fixedRealFourier C (slice volume (A.setting.list (scalarField A.mass)) 0) ≤
        ENNReal.ofReal (capCost K₀ p * η) := by
  let P := Root.leaf (A.B.P₀ A.z)
  let F := (A.B.cap A.z).w
  let G := scalar (A.B.cap A.z).mass
  have hb : coordinate p P F + coordinate p P G ≤ ENNReal.ofReal (K₀*η) := A.bounds.cap.blocks
  obtain ⟨u,hu,hw⟩ := Cap.list_bound A F ((le_self_add.trans hb).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨v,hv,hm⟩ := Cap.list_bound A G ((le_add_self.trans hb).trans_lt ENNReal.ofReal_lt_top)
  have he : slice volume (A.setting.list A.w) 0 = u := slice_of_ae hu.symm
  have he' : slice volume (A.setting.list (scalarField A.mass)) 0 = v := slice_of_ae hv.symm
  refine ⟨(Lp.memLp u).ae_eq hu,(Lp.memLp v).ae_eq hv,?_⟩
  have hk := zero_le_one.trans A.input.one
  rw [he,he',capCost,abs_of_nonneg hk,mul_assoc,
    ENNReal.ofReal_mul (zero_le_one.trans (Cap.width_one _ _))]
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [mul_add]
  exact add_le_add (hw.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))
    (hm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _))

theorem initial :
    MemLp (fun x => A.setting.list A.w (0,x)) 2 volume ∧
    MemLp (fun x => A.mass (0,x)) 2 volume ∧
    fixedRealFourier C (slice volume (A.setting.list A.w) 0) +
      fixedRealFourier C (slice volume A.mass 0) ≤ ENNReal.ofReal (capCost K₀ p * η) := by
  obtain ⟨hu,hv,hh⟩ := initial_list A
  let f := A.setting.list (scalarField A.mass)
  let v := slice volume f 0
  have he : ⇑(Cap.entry.compLpL 2 volume v) =ᵐ[volume] fun x => A.mass (0,x) :=
    (Cap.entry.coeFn_compLpL v).trans (((coe_slice (f := f) hv).fun_comp Cap.entry).trans
      (.of_forall fun x => Cap.scalar_entry A _ (0,x)))
  refine ⟨hu,(Lp.memLp _).ae_eq he,?_⟩
  rw [slice_of_ae (f := A.mass) he.symm]
  exact (add_le_add le_rfl (Cap.entry_bound C v)).trans hh

end Curvature.Optical.Bootstrap.Joint
