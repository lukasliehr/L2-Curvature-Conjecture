import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Parabolic.Pointwise.Parameter
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Evaluation and all three types of partial derivatives

Each partial derivative is again the evaluation of a family of the
same kind. The time statement retains both one-sided derivatives.
-/

open Set Filter MeasureTheory
open scoped Real Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Pointwise
open Sobolev (Domain Hs axis directional)
open CurveIntegral (extend)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} {P : Set E}

namespace Family
variable (F : Family hab P) {p : E} {t : ℝ}


def probe (x : Plane) : H (2:ℕ) →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (Hs.representativeMap (by norm_num))

theorem time_jet (hp : p ∈ P) (y : Plane) :
    Time.IsJet (Icc a b) ⊤ (fun t => F.value (p,t,y)) (fun l t => F.timeValue l (p,t,y)) :=
  ⟨fun _ _ => rfl,fun l _ =>
    ((probe y).continuous.comp (F.section_continuous l 2 p)).continuousOn,
    fun l _ _ ht => (probe y).hasFDerivAt.comp_hasDerivWithinAt _ (F.section_derivative l 2 hp ht)⟩

theorem time_eq (hp : p ∈ P) (y : Plane) (l : ℕ) :
    EqOn (iteratedDerivWithin l (fun s => F.value (p,s,y)) (Icc a b))
      (fun s => F.timeValue l (p,s,y)) (Icc a b) :=
  ((F.time_jet hp y).eq_iterated (uniqueDiffOn_Icc hab) l le_top).symm

theorem represented (hp : p ∈ P) (ht : t ∈ Icc a b) (l j : ℕ) :
    (fun y => iteratedDerivWithin l (fun r => F.value (p,r,y)) (Icc a b) t) =ᵐ[volume]
      Hs.realPhysical (Nat.cast_nonneg j) (F.V l j p ⟨t,ht⟩) :=
  (F.time_ae hp ht l j).mono (fun y hy => (F.time_eq hp y l ht).trans hy)

theorem value_continuous : ContinuousOn F.value (strip a b P) := by
  let c (t : ℝ) : Icc a b :=
    ⟨min b (max a t),le_min hab.le (le_max_left _ _),min_le_left _ _⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hp : ContinuousOn (fun z : Point E => F.V 0 2 z.1) (strip a b P) :=
    (F.smooth 0 2).continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have ht : ContinuousOn (fun z : Point E => F.sectionAt 0 2 z.1 z.2.1) (strip a b P) :=
    continuous_eval.comp_continuousOn (hp.prodMk
      (hc.comp (continuous_fst.comp continuous_snd)).continuousOn)
  let L : H (2:ℕ) →L[ℝ] (Plane →ᵇ ℝ) := Hs.representativeMap (by norm_num)
  exact continuous_eval.comp_continuousOn ((L.continuous.comp_continuousOn ht).prodMk
    (continuous_snd.comp continuous_snd).continuousOn)

theorem value_bound {K : Set E} (hk : IsCompact K) (hs : K ⊆ P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip a b K, ‖F.value z‖ ≤ B := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ((F.smooth 0 2).continuousOn.mono hs)
  refine ⟨CS * max 0 B,mul_nonneg CS_pos.le (le_max_left _ _),?_⟩
  rintro ⟨p,t,y⟩ ⟨hp,ht,_⟩
  refine (CS_bound (F.sectionAt 0 2 p t) y).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ CS_pos.le
  rw [show F.sectionAt 0 2 p t = F.V 0 2 p ⟨t,ht⟩ from F.sectionAt_coe _ _ p ⟨t,ht⟩]
  exact ((F.V 0 2 p).norm_coe_le_norm _).trans ((hB p hp).trans (le_max_right _ _))

def paramPart (z : Point E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun q => F.value (q,z.2)) z.1

def spatialPart (z : Point E) : Plane →L[ℝ] ℝ :=
  fderiv ℝ (fun y => F.value (z.1,z.2.1,y)) z.2.2

theorem param_diff (hp : p ∈ P) (t : ℝ) (y : Plane) :
    HasFDerivAt (fun q => F.value (q,t,y)) (F.paramPart (p,t,y)) p := by
  let c : Icc a b := ⟨min b (max a t),le_min hab.le (le_max_left _ _),min_le_left _ _⟩
  exact ((probe y).hasFDerivAt.comp p
    (F.derivative_eval hp 0 2 c)).differentiableAt.hasFDerivAt

theorem paramPart_apply (hp : p ∈ P) (t : ℝ) (y : Plane) (v : E) :
    F.paramPart (p,t,y) v = (F.param v).value (p,t,y) := by
  let c : Icc a b := ⟨min b (max a t),le_min hab.le (le_max_left _ _),min_le_left _ _⟩
  exact DFunLike.congr_fun ((probe y).hasFDerivAt.comp p
    (F.derivative_eval hp 0 2 c)).fderiv v

theorem spatial_smooth (hp : p ∈ P) (t : ℝ) :
    ContDiff ℝ ∞ (fun y => F.value (p,t,y)) := by
  apply contDiff_infty.mpr
  intro k
  change ContDiff ℝ k (fun y => F.timeValue 0 (p,t,y))
  rw [F.at_order 0 (by omega : 2 ≤ k+2) hp]
  exact Hs.realRepresentative_contDiff (by push_cast; linarith) _

theorem spatial_diff (hp : p ∈ P) (t : ℝ) (y : Plane) :
    HasFDerivAt (fun x => F.value (p,t,x)) (F.spatialPart (p,t,y)) y :=
  ((F.spatial_smooth hp t).differentiable (by simp) y).hasFDerivAt

theorem spatialPart_axis (hp : p ∈ P) (t : ℝ) (y : Plane) (i : Fin 2) :
    F.spatialPart (p,t,y) (axis i) = (F.spatial i).value (p,t,y) := by
  change fderiv ℝ (fun x => F.timeValue 0 (p,t,x)) y (axis i) =
    Hs.realRepresentative (partialAt 2 i (F.sectionAt 0 3 p t)) y
  rw [F.at_order 0 (by decide : 2 ≤ 3) hp,partialAt,ContinuousLinearMap.comp_apply,
    D1_value (by norm_num),realLower_value (by norm_num)]

theorem spatialPart_apply (hp : p ∈ P) (t : ℝ) (y v : Plane) :
    F.spatialPart (p,t,y) v = ∑ i, v i • (F.spatial i).value (p,t,y) := by
  have he := Sobolev.sum_coord_axis v
  conv_lhs => rw [← he,map_sum]
  simp only [map_smul,F.spatialPart_axis hp]

end Family
end Curvature.Parabolic.Pointwise
