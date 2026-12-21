import Curvature.Regional.Balance.Basic
import Curvature.Registration.StripData.Reference

/-!
# Restricting a relative spacetime chart to a whole leaf

Lemma 120.15 (`st:a20-low-transfer-masks:balance`). The slice chart
is on the original leaf, even at the upper time face. The normal
product supplies a smooth retraction onto that leaf. Its use outside
the parameter domain does not alter the chart on the domain.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration
open Bel (ChartPoint ChartSpace Region)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region} (A : Chart R B) (r : R.J)

def onLeaf (x : ChartSpace) := R.label r (R.P (A.Y (r.val,x)))

theorem onLeaf_val {x : ChartSpace} (hx : x ∈ B.spatialSlice r.val) :
    (A.onLeaf r x).val = A.Y (r.val,x) := by
  rw [onLeaf,R.label_val]
  have h : R.τ (A.Y (r.val,x)) = r.val := A.clock _ hx
  simpa only [h] using R.product_right (A.Y (r.val,x))

theorem onLeaf_smooth : ContMDiffOn S S ∞ (A.onLeaf r) (B.spatialSlice r.val) := by
  have hh : ContMDiff S D₄ ∞ (fun x : ChartSpace => (r.val,x)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact (R.label r).contMDiff.comp_contMDiffOn (R.readout.2.comp_contMDiffOn
    (A.smooth.comp hh.contMDiffOn fun _ hx => hx))

theorem onLeaf_inverse_smooth :
    ContMDiffOn S S ∞ (fun y : R.Slice r => (A.e.invFun y.val).2) (Subtype.val ⁻¹' A.e.target) :=
  (show ContMDiff D₄ S ∞ (Prod.snd : ChartPoint → ChartSpace) from contDiff_snd.contMDiff
    ).comp_contMDiffOn (A.inverse.comp (R.slab.level r).smooth.contMDiffOn (fun _ hx => hx))

theorem inverse_point {p : R.Slice r} (hp : p.val ∈ A.e.target) :
    (r.val,(A.e.invFun p.val).2) = A.e.invFun p.val := by
  have ho : A.e.invFun p.val ∈ B.O := A.source ▸ A.e.map_target' hp
  refine Prod.ext ?_ rfl
  exact p.property.symm.trans ((congrArg R.τ (A.e.right_inv' hp).symm).trans
    (A.clock _ ho))

def leafChart : OpenPartialHomeomorph ChartSpace (R.Slice r) where
  toFun := A.onLeaf r
  invFun y := (A.e.invFun y.val).2
  source := B.spatialSlice r.val
  target := Subtype.val ⁻¹' A.e.target
  map_source' x hx := by
    rw [mem_preimage,A.onLeaf_val r hx]
    exact A.mem_target hx
  map_target' y hy := by
    change (r.val,(A.e.invFun y.val).2) ∈ B.O
    rw [A.inverse_point r hy,← A.source]
    exact A.e.map_target' hy
  left_inv' x hx := by
    rw [A.onLeaf_val r hx]
    exact congrArg Prod.snd (A.e.left_inv' (A.mem_source hx))
  right_inv' y hy := by
    apply Subtype.ext
    have hh : (A.e.invFun y.val).2 ∈ B.spatialSlice r.val := by
      change (r.val,(A.e.invFun y.val).2) ∈ B.O
      rw [A.inverse_point r hy,← A.source]
      exact A.e.map_target' hy
    rw [A.onLeaf_val r hh,A.inverse_point r hy]
    exact A.e.right_inv' hy
  open_source := B.spatialSlice_open B.openW r.val
  open_target := A.target_open.preimage continuous_subtype_val
  continuousOn_toFun := (A.onLeaf_smooth r).continuousOn
  continuousOn_invFun := (A.onLeaf_inverse_smooth r).continuousOn

theorem leafChart_source : (A.leafChart r).source = B.spatialSlice r.val := rfl
theorem leafChart_target : (A.leafChart r).target = Subtype.val ⁻¹' A.e.target := rfl
theorem leafChart_apply {x : ChartSpace} (hx : x ∈ B.spatialSlice r.val) :
    (A.leafChart r x).val = A.Y (r.val,x) := A.onLeaf_val r hx

theorem leafChart_smooth :
    ContMDiffOn S S ∞ (A.leafChart r) (A.leafChart r).source := A.onLeaf_smooth r

theorem leafChart_inverse :
    ContMDiffOn S S ∞ (A.leafChart r).symm (A.leafChart r).target :=
  A.onLeaf_inverse_smooth r

end Curvature.Regional.Balance.Chart
