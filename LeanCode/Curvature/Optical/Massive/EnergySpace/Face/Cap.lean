import Curvature.Optical.Massive.EnergySpace.Face.Leaves
import Curvature.Optical.Bootstrap.Energy.Cap
import Curvature.Optical.Massive.Setting
import Curvature.Optical.Massive.EnergySpace.Leaf

/-!
# Cap comparison with only the slice hypotheses

Use the dense-core argument of `Bootstrap.Energy.Cap` with
the initial leaf of a massive face. The family has a uniform
slice L⁴ bound. No mixed maximal bound for its connection occurs.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Face

open Sharp (X)
open Sharp.Frame (Leaf ListSpace basis frameFactor)
open Sharp.Frame.Leaf (Test)
open Sobolev (L2Class)
open Heat.Parameter (Time)
open Bootstrap.Energy (lift lift_ae lift_dense lift_norm planar_dense size_dense norm_rows)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Leaves C₀ h η s E M) (hc : h+η ≤ (2*C₀)⁻¹)
    {r : ℕ}

open scoped Sharp.Frame.Leaf
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

abbrev L (t : Time s) := (D.family hc).leaf t

def comparison : Hodge.Comparison D.toSetting where
  K _ := 4*C₀
  one t := (L D hc t).P.one_le
  bounds t := (L D hc t).P.bounds

include hc

theorem measure (t : Time s) : (L D hc t).P.μ = D.area t :=
  atTime_area D.toSetting t

theorem derivative (t : Time s) (f : X → ListSpace r) (x : X) (i : Fin 2) :
    (L D hc t).derivative f x (D.e t x i) = D.grad t.property f x i :=
  (comparison D hc).derivative t f x i

theorem length (t : Time s) (f : X → ListSpace r) (x : X) :
    (L D hc t).gradLength f x = ‖D.grad t.property f x‖ := by
  apply (sq_eq_sq₀ (show 0 ≤ (L D hc t).gradLength f x from norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_rows,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun v => ‖v‖^2) (derivative D hc t f x i)

omit hc in
private theorem norm_sub_eq {μ ν : Measure X} (hm : μ = ν)
    (u a : Lp (ListSpace r) 2 μ) (v b : Lp (ListSpace r) 2 ν)
    (f : X → ListSpace r) (hu : ⇑u =ᵐ[μ] v) (ha : ⇑a =ᵐ[μ] f) (hb : ⇑b =ᵐ[ν] f) :
    ‖u - a‖ = ‖v - b‖ := by
  subst ν
  exact congrArg norm (congrArg₂ (· - ·) (Lp.ext hu) (Lp.ext (ha.trans hb.symm)))

theorem distance (t : Time s) (u : D.H0 t ℝ r) (v : (L D hc t).Pivot r)
    (huv : ⇑u =ᵐ[volume] v) (f : Test r) :
    ‖u - D.include₁ t.property ℝ r (lift D.toSetting t.property f)‖ =
    ‖v - (L D hc t).include₁ r ((L D hc t).lift f)‖ :=
  norm_sub_eq (measure D hc t).symm u _ v _ f
    ((D.area_ae t.property).mpr huv) (lift_ae D.toSetting t.property f) ((L D hc t).lift_ae f)

theorem norm_eq (t : Time s) (f : Test r) :
    ‖lift D.toSetting t.property f‖ = ‖(L D hc t).lift f‖ := by
  have hg : (L D hc t).gradLength f = fun x => ‖D.grad t.property f x‖ :=
    funext (length D hc t f)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lift_norm,Leaf.lift_norm,Leaf.testNorm,Real.sq_sqrt (by positivity),hg,
    eLpNorm_norm,measure D hc t]

theorem size_eq (t : Time s) (u : D.H0 t ℝ r) (v : (L D hc t).Pivot r)
    (huv : ⇑u =ᵐ[volume] v) (a : ℝ) :
    D.HsSize t.property a u = ((L D hc t).pair r).size a v :=
  size_dense (D.include₁ t.property ℝ r) (D.include₁_injective t.property ℝ r)
    ((L D hc t).include₁ r) ((L D hc t).include₁_injective r)
    (lift_dense D.toSetting t.property) (planar_dense (L D hc t))
    (distance D hc t u v huv) (norm_eq D hc t) a

abbrev initial := L D hc ⟨0,D.initial⟩

theorem cap (v : L2Class 2 (ListSpace r)) :
    D.capSize v = ((initial D hc).pair r).size (1/2) (((initial D hc).read r).symm v) := by
  let L₀ := initial D hc
  have hμ : L₀.P.μ = D.area 0 := measure D hc ⟨0,D.initial⟩
  have hm : MemLp v 2 (D.area 0) := by
    rw [← hμ]
    exact (Lp.memLp ((L₀.read r).symm v)).ae_eq (L₀.unread_ae r v)
  rw [Hodge.Setting.capSize,dif_pos hm]
  have h₀ : ⇑(hm.toLp _) =ᵐ[volume] v := (D.area_ae D.initial).mp hm.coeFn_toLp
  have h₁ : ⇑((L₀.read r).symm v) =ᵐ[volume] v := L₀.P.ae_iff.mp (L₀.unread_ae r v)
  exact size_eq D hc ⟨0,D.initial⟩ (hm.toLp _) ((L₀.read r).symm v)
    (h₀.trans h₁.symm) (1/2)

theorem cap_bounds (v : L2Class 2 (ListSpace r)) :
    Sharp.Euclidean.realSize (1/2) v ≤ ENNReal.ofReal (frameFactor (4*C₀) r (1/2)) * D.capSize v ∧
    D.capSize v ≤ ENNReal.ofReal (frameFactor (4*C₀) r (1/2)) * Sharp.Euclidean.realSize (1/2) v := by
  let B := initial D hc
  have hh := B.fractional_read r Sharp.PlaneSobolev.half_range ((B.read r).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hh
  rw [cap D hc]
  exact ⟨hh,B.fractional_unread r Sharp.PlaneSobolev.half_range v⟩

end Curvature.Optical.Massive.EnergySpace.Face
