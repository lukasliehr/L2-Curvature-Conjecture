import Curvature.Geometry.Christoffel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology

/-!
# Time families on a fixed chart

For `st:geometry:curvature-variation` and `st:fd039-1:connection-speed`,
let `F` be smooth on `J × U`, where `J` is an interval with interior and
`U` is open. The spatial derivative and the time derivative within `J`
are restrictions of the full derivative within the product, so both are
jointly smooth and they commute, also at an endpoint of `J`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Geometry.CurvatureVariation

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : Set ℝ} {U : Set E}
    {F : ℝ × E → W} {z : ℝ × E}

/-- The derivative in the space variable at a fixed time. -/
def space (F : ℝ × E → W) (z : ℝ × E) : E →L[ℝ] W := fderiv ℝ (fun y => F (z.1,y)) z.2

/-- The time derivative within the given interval at a fixed point. -/
def rate (J : Set ℝ) (F : ℝ × E → W) (z : ℝ × E) : W :=
  derivWithin (fun s => F (s,z.2)) J z.1

/-- An interval with interior, with or without its endpoints. -/
structure Interval (J : Set ℝ) : Prop where
  convex : Convex ℝ J
  interior : (interior J).Nonempty

theorem Interval.closed {a b : ℝ} (h : a < b) : Interval (Icc a b) :=
  ⟨convex_Icc a b,by rw [interior_Icc]; exact nonempty_Ioo.mpr h⟩

theorem Interval.open (hJ : IsOpen J) (hc : J.OrdConnected) (hn : J.Nonempty) : Interval J :=
  ⟨hc.convex,by rwa [hJ.interior_eq]⟩

theorem Interval.unique (hJ : Interval J) : UniqueDiffOn ℝ J :=
  uniqueDiffOn_convex hJ.convex hJ.interior

theorem Interval.product (hJ : Interval J) (hU : IsOpen U) : UniqueDiffOn ℝ (J ×ˢ U) :=
  UniqueDiffOn.prod hJ.unique hU.uniqueDiffOn

omit [NormedSpace ℝ E] in
theorem Interval.dense (hJ : Interval J) (hU : IsOpen U) (hz : z ∈ J ×ˢ U) :
    z ∈ closure (_root_.interior (J ×ˢ U)) := by
  rw [interior_prod_eq,closure_prod_eq,hJ.convex.closure_interior_eq_closure_of_nonempty_interior
    hJ.interior,hU.interior_eq]
  exact ⟨subset_closure hz.1,subset_closure hz.2⟩

section

variable (hJ : Interval J) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (J ×ˢ U))

include hF in
theorem full (hz : z ∈ J ×ˢ U) :
    HasFDerivWithinAt F (fderivWithin ℝ F (J ×ˢ U) z) (J ×ˢ U) z :=
  (hF.differentiableOn (by simp) z hz).hasFDerivWithinAt

include hU hF in
theorem hasSpace (hz : z ∈ J ×ˢ U) : HasFDerivAt (fun y => F (z.1,y))
    ((fderivWithin ℝ F (J ×ˢ U) z).comp (.inr ℝ ℝ E)) z.2 := by
  refine ((full hF hz).comp (f := fun y : E => (z.1,y)) z.2 (s := U)
    (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt fun y hy => ⟨hz.1,hy⟩).hasFDerivAt
      (hU.mem_nhds hz.2)

include hU hF in
theorem space_eq (hz : z ∈ J ×ˢ U) :
    space F z = (fderivWithin ℝ F (J ×ˢ U) z).comp (.inr ℝ ℝ E) :=
  (hasSpace hU hF hz).fderiv

include hF in
theorem hasRate (hz : z ∈ J ×ˢ U) : HasDerivWithinAt (fun s => F (s,z.2))
    (fderivWithin ℝ F (J ×ˢ U) z (1,0)) J z.1 := by
  have h := (full hF hz).comp_hasDerivWithinAt z.1 (f := fun s : ℝ => (s,z.2)) (s := J)
    ((hasDerivWithinAt_id z.1 J).prodMk (hasDerivWithinAt_const z.1 J z.2))
      fun s hs => ⟨hs,hz.2⟩
  exact h

include hJ hF in
theorem rate_eq (hz : z ∈ J ×ˢ U) :
    rate J F z = fderivWithin ℝ F (J ×ˢ U) z (1,0) :=
  (hasRate hF hz).derivWithin (hJ.unique z.1 hz.1)

include hJ hF in
theorem hasRate' (hz : z ∈ J ×ˢ U) :
    HasDerivWithinAt (fun s => F (s,z.2)) (rate J F z) J z.1 := by
  rw [rate_eq hJ hF hz]
  exact hasRate hF hz

include hJ hU hF in
theorem space_smooth : ContDiffOn ℝ ∞ (space F) (J ×ˢ U) :=
  ((hF.fderivWithin (hJ.product hU) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_comp
    contDiffOn_const).congr fun _ hz => space_eq hU hF hz

include hJ hU hF in
theorem rate_smooth : ContDiffOn ℝ ∞ (rate J F) (J ×ˢ U) :=
  ((hF.fderivWithin (hJ.product hU) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
    contDiffOn_const).congr fun _ hz => rate_eq hJ hF hz

include hJ hU hF in
/-- The two derivatives commute at every point, including the ends of the interval. -/
theorem rate_space (hz : z ∈ J ×ˢ U) : rate J (space F) z = space (rate J F) z := by
  have hd := full (hF.fderivWithin (hJ.product hU) (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)) hz
  have hs := (hF z hz).isSymmSndFDerivWithinAt
    (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞) : WithTop ℕ∞) ≤ ∞))
      (hJ.product hU) (hJ.dense hU hz) hz
  have h₁ := (hd.clm_comp (hasFDerivWithinAt_const (ContinuousLinearMap.inr ℝ ℝ E) z _)).congr
    (fun w hw => space_eq hU hF hw) (space_eq hU hF hz)
  have h₂ := (hd.clm_apply (hasFDerivWithinAt_const ((1:ℝ),(0:E)) z _)).congr
    (fun w hw => rate_eq hJ hF hw) (rate_eq hJ hF hz)
  rw [rate_eq hJ (space_smooth hJ hU hF) hz,space_eq hU (rate_smooth hJ hU hF) hz,
    h₁.fderivWithin (hJ.product hU z hz),h₂.fderivWithin (hJ.product hU z hz)]
  ext v
  simpa using hs (1,0) (0,v)

end

end Curvature.Geometry.CurvatureVariation
