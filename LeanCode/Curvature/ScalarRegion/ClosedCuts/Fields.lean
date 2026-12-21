import Curvature.ScalarRegion.ClosedCuts.Spacelike
import Curvature.ScalarRegion.ClosedCuts.Stress

/-!
# Finite scalar arrays on the shifted chart

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). Real components can
have an arbitrary finite index type, including the empty type.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

inductive Kind where
  | energy
  | value

structure Field (R : CutData) (K : Type*) where
  z : K → ChartPoint → ℝ
  smooth : ∀ i, ∀ p ∈ R.Ω ∪ R.Γ, Germ R.O p (z i)

namespace Field
variable {R : CutData} {K : Type*} (Z : Field R K) {p : ChartPoint} {x : ChartSpace}

def d (i : K) := fderivWithin ℝ (Z.z i) R.O

theorem derivative (i : K) (hp : p ∈ R.Ω ∪ R.Γ) : Germ R.O p (Z.d i) :=
  Germ.derivative (Z.smooth i p hp) R.unique

theorem graph_tangent (hx : x ∈ R.B) (i : K) (v : ChartSpace) :
    fderiv ℝ (Z.z i ∘ R.graph) x v =
      Z.d i (R.graph x) (column (fderiv ℝ R.h x) v) := by
  obtain ⟨G,U,ho,hu,hG,he⟩ := Z.smooth i (R.graph x) (Or.inr ⟨x,hx,rfl⟩)
  have he' : G ∘ R.graph =ᶠ[𝓝 x] Z.z i ∘ R.graph := by
    have hc := R.continuous_graph.continuousAt (isOpen_ball.mem_nhds hx)
    filter_upwards [isOpen_ball.eventually_mem hx,hc.eventually (ho.eventually_mem hu)]
      with y hy hy' using he ⟨R.graph_sub hy,hy'⟩
  have hh := (R.smoothh.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ R.graph x := hh.prodMk differentiableAt_id
  rw [← he'.fderiv_eq, fderiv_comp _ ((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt
    (by simp)) hD,R.graph_derivative hx,d,ChartSmooth.derivative_eq R.unique ho hG he
      (R.graph_sub hx) hu]
  rfl

variable [Fintype K]

def valueSq (p : ChartPoint) := ∑ i, Z.z i p ^ 2
def normalSq (p X : ChartPoint) := ∑ i, Z.d i p X ^ 2
def spatialSq (p X : ChartPoint) := ∑ i, tangentSq (R.g p) X (Z.d i p)

def Q (p X : ChartPoint) : row := ∑ i, stress (R.g p) (Z.d i p) X

def P (k : Kind) (p : ChartPoint) : row :=
  match k with
  | .energy => Z.Q p (R.T p)
  | .value => -Z.valueSq p • R.g p (R.T p)

theorem spatial_sum (hp : p ∈ R.O) {e : Basis Slot ℝ ChartPoint}
    (he : Observer.LorentzFrame (R.g p).toBilinForm e 0) :
    Z.spatialSq p (e 0) = ∑ i, ∑ j : Spatial, Z.d i p (e j.succ)^2 :=
  Finset.sum_congr rfl fun _ _ => tangent_sum (R.invertible hp) _ he

theorem spatial_nonneg (hp : p ∈ R.O) {X : ChartPoint} (hu : R.g p X X = -1) :
    0 ≤ Z.spatialSq p X := by
  obtain ⟨_,hb⟩ := R.frame p hp
  obtain ⟨b,hb',he⟩ := hb.adapt (R.symm hp) hu
  rw [← hb',Z.spatial_sum hp he]
  positivity

theorem value_nonneg (p : ChartPoint) : 0 ≤ Z.valueSq p := by unfold valueSq; positivity
theorem normal_nonneg (p X : ChartPoint) : 0 ≤ Z.normalSq p X := by unfold normalSq; positivity

theorem Q_apply (p X Y : ChartPoint) :
    Z.Q p X Y = ∑ i, stress (R.g p) (Z.d i p) X Y := by
  rw [Q,sum_apply]

theorem Q_symmetric (hp : p ∈ R.O) (X Y : ChartPoint) : Z.Q p X Y = Z.Q p Y X := by
  rw [Z.Q_apply,Z.Q_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [stress_eval,stress_eval,R.symm hp X Y,mul_comm]

theorem Q_bounds (hp : p ∈ R.O) {X Y : ChartPoint} (hu : R.g p X X = -1)
    (hy : R.g p Y Y ≤ 0) (hf : R.g p Y X < 0) :
    0 ≤ Z.Q p X Y ∧
      Z.Q p X Y ≤ -R.g p Y X * (Z.normalSq p X + Z.spatialSq p X) := by
  obtain ⟨_,he⟩ := R.frame p hp
  have h := stress_bounds (R.invertible hp) (R.symm hp) he hu hy hf
  rw [Z.Q_apply,normalSq,spatialSq,← Finset.sum_add_distrib,Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun i _ => (h (Z.d i p)).1,
    Finset.sum_le_sum fun i _ => (h (Z.d i p)).2⟩

theorem Q_germ (hp : p ∈ R.Ω ∪ R.Γ) :
    Germ R.O p (fun y => Z.Q y (R.T y)) := by
  have ho := R.union_subset hp
  have ht := R.smoothT p ho
  have hg := Germ.apply (R.smoothg p ho) ht
  have hv := R.smooth_inverse p ho
  have h (i : K) : Germ R.O p (fun y => stress (R.g y) (Z.d i y) (R.T y)) := by
    have hd := Z.derivative i hp
    have ha := Germ.apply hd (Germ.apply hv hd)
    have hhalf : Germ R.O p (fun q => Z.d i q ((R.g q).inverse (Z.d i q)) / 2) := by
      simp only [div_eq_mul_inv]
      exact Germ.smul ha (Germ.const _)
    exact Germ.sub (Germ.smul (Germ.apply hd ht) hd) (Germ.smul hhalf hg)
  exact Germ.sum h

theorem good (k : Kind) : R.Good (Z.P k) := by
  constructor
  · intro p hp
    cases k with
    | energy => exact Z.Q_germ hp
    | value =>
      have ho := R.union_subset hp
      have h (i : K) : Germ R.O p (fun q => Z.z i q ^ 2) := by
        simp only [sq]
        exact Germ.smul (Z.smooth i p hp) (Z.smooth i p hp)
      exact Germ.smul (Germ.neg (Germ.sum h)) (Germ.apply (R.smoothg p ho) (R.smoothT p ho))
  · intro p hp Y hY
    have ho := R.union_subset hp
    cases k with
    | energy => exact (Z.Q_bounds ho (R.unit p ho) hY.2.1 hY.2.2).1
    | value =>
      change 0 ≤ -Z.valueSq p * R.g p (R.T p) Y
      rw [R.symm ho]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Z.value_nonneg p)) hY.2.2.le

theorem tilt_pos (R : CutData) : 0 < R.tilt := by
  have hx : (0 : ChartSpace) ∈ R.B :=
    R.core_subset (mem_closedBall_self R.radius_pos.le)
  refine lt_of_lt_of_le (neg_pos.mpr ?_) (R.tilt_le _ hx)
  rw [R.symm (p := (R.h 0,0)) (R.graph_sub hx)]
  exact R.graph_future _ hx

def graphSq (x : ChartSpace) :=
  Z.valueSq (R.graph x) + Z.spatialSq (R.graph x) (R.T₀ x) + Z.normalSq (R.graph x) (R.T₀ x)

theorem graph_bound (k : Kind) (hx : x ∈ R.B) :
    R.initial (Z.P k) x ≤ R.tilt * Z.graphSq x := by
  let p := R.graph x
  have h := R.graph_sub hx
  have hv := Z.value_nonneg p
  have ht := Z.normal_nonneg p (R.T₀ x)
  have hs := Z.spatial_nonneg h (R.graph_unit _ hx)
  have hℓ : -R.g p (R.T p) (R.T₀ x) ≤ R.tilt := R.tilt_le _ hx
  cases k with
  | energy =>
    change Z.Q p (R.T p) (R.T₀ x) ≤ _
    rw [Z.Q_symmetric h]
    refine (Z.Q_bounds h (R.graph_unit _ hx) (R.future h).2.1
      ((R.symm h _ _).trans_lt (R.graph_future _ hx))).2.trans ?_
    exact mul_le_mul hℓ (by unfold graphSq; unfold p at *; linarith only [hv])
      (add_nonneg ht hs) (tilt_pos R).le
  | value =>
    change -Z.valueSq p * R.g p (R.T p) (R.T₀ x) ≤ _
    rw [neg_mul,mul_comm,← neg_mul]
    exact mul_le_mul hℓ (by unfold graphSq; unfold p at *; linarith only [hs,ht]) hv (tilt_pos R).le

end Field
end Curvature.ScalarRegion
