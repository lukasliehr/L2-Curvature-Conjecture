import Curvature.Initial.ForcedStrip.Forcing.Velocity.Bulk
import Curvature.Initial.ForcedStrip.Forcing.First

/-!
# Uniform leaf norms for products in NP

Lemma 49.16 (`st:initial-angular:r-forcing`). The time supremum in
the second-form assumption already controls every horizontal
component at order one half. Lowering to zero and changing the
area element gives the required second norm of k.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
local notation "M" => F.M₁ w g d
local notation "A" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + A + Y)
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal CL
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

include H hs in
theorem k_sup (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (magnitude g (kArray k))) ≤ 72 * Z := by
  refine iSup₂_le fun s ht => ?_
  have hk := regular_k H w
  have hc (i : Slot 0 2) : Continuous (F.pullScalar w (Norms.components (kArray k) i) s) :=
    (Leaf.smooth_of_regular (hk.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff) s).pull_continuous ht
  have hb : Norms.componentsH F w s (1/2) (Norms.components (kArray k)) ≤ Z :=
    le_self_add.trans ((le_iSup₂_of_le s ht le_rfl).trans (le_add_self.trans (H.low.second w)))
  have hl : Norms.componentsH F w s 0 (Norms.components (kArray k)) ≤
      Norms.componentsH F w s (1/2) (Norms.components (kArray k)) :=
    Finset.sum_le_sum fun _ _ => Norms.lower_le (by norm_num) _
  exact (Norms.tensor_comparison H.ambient ht (H.low.slope_bound w s ht) hc).1.trans
    (mul_le_mul' (FirstNormal.two_cost H hs) (hl.trans hb))

namespace ProductEstimate

def low (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :=
  vectorSize g (F.dP g w (F.a g w)) x + |F.q g w x| +
    magnitude g (F.thetaArray g w) x + magnitude g (kArray k) x

def angular (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  magnitude g (F.T₁ w g d) x + vectorSize g (F.vectorN g w (F.W w g d)) x

/-- A time supremum of the true second norms on the graph leaves. -/
structure Uniform (F : Phase) (g : Field) (w : Sphere) (u : Ambient → ℝ) (b : ℝ≥0∞) : Prop where
  continuous : ContinuousOn u (F.S w)
  bound : timeSup (fun s => leafLp F g w s 2 u) ≤ b

theorem Uniform.add {u v : Ambient → ℝ} {b c : ℝ≥0∞} (hu : Uniform F g w u b)
    (hv : Uniform F g w v c) : Uniform F g w (fun x => u x + v x) (b+c) := by
  refine ⟨hu.continuous.add hv.continuous,iSup₂_le fun s ht => ?_⟩
  have hc : Continuous (F.pullScalar w u s) :=
    hu.continuous.comp_continuous (F.chart w ht).1.continuous (fun _ => F.mem w ⟨ht,trivial⟩)
  have hd : Continuous (F.pullScalar w v s) :=
    hv.continuous.comp_continuous (F.chart w ht).1.continuous (fun _ => F.mem w ⟨ht,trivial⟩)
  exact (eLpNorm_add_le hc.aestronglyMeasurable hd.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add
      ((le_iSup₂_of_le s ht le_rfl).trans hu.bound) ((le_iSup₂_of_le s ht le_rfl).trans hv.bound))

include H hs

theorem low_sup : Uniform F g w (low F g k w) (75*Z) := by
  have hp : Uniform F g w (vectorSize g p) Z :=
    ⟨p_continuous H w,iSup₂_le fun _ h => FirstNormal.p_leaf_two H w h⟩
  have hq : Uniform F g w (fun x => |q x|) Z := by
    refine ⟨((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn.abs,iSup₂_le fun s ht => ?_⟩
    refine (eLpNorm_mono ?_).trans (FirstNormal.q_leaf_two H w ht)
    intro y
    simp [Phase.pullScalar,Real.norm_eq_abs]
  have ht : Uniform F g w (magnitude g θ) Z :=
    ⟨theta_continuous H w,by rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]; exact FirstNormal.theta_sup H w⟩
  have hk : Uniform F g w (magnitude g (kArray k)) (72*Z) :=
    ⟨VectorTrace.magnitude_continuous H (regular_k H w),k_sup H hs w⟩
  have hh := ((hp.add hq).add ht).add hk
  exact ⟨hh.continuous,hh.bound.trans_eq (by ring)⟩

theorem angular_sup : Uniform F g w (angular F g w d) ((72*C + D)*B) := by
  have ht : Uniform F g w (magnitude g T) (72*C*Y) :=
    ⟨VectorTrace.magnitude_continuous H (H.inverse.regular_T₁ H.ambient d),
      iSup₂_le fun _ h => FirstNormal.firstTheta_leaf_two H hs d h⟩
  have hu : Uniform F g w (vectorSize g U) (D*B) := by
    refine ⟨LapseMultipliers.normal_continuous H (H.inverse.regular_W H.ambient d),?_⟩
    have hz : δ*M ≤ M := mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)
    have hd := (FirstNormal.derivative_sup H hs d).trans (mul_le_mul_right
      ((add_le_add le_rfl hz).trans_eq (show Y + A + M = B by ac_rfl)) D)
    refine iSup₂_le fun s hh => le_trans ?_ ((le_iSup₂_of_le s hh le_rfl).trans hd)
    refine eLpNorm_mono fun y => ?_
    have hx := F.mem w (z := (s,y)) ⟨hh,trivial⟩
    simp only [Phase.pullScalar,vectorSize,Real.norm_eq_abs]
    have hn (z : Ambient) : 0 ≤ length (g z) (U z) := Real.sqrt_nonneg _
    have hb (z : Ambient) : 0 ≤ F.vectorDLength g w W z := Real.sqrt_nonneg _
    rw [abs_of_nonneg (hn _),abs_of_nonneg (hb _)]
    apply le_of_sq_le_sq _ (hb _)
    rw [LapseMultipliers.derivative_sq H hx]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [add_mul]
  exact ⟨(ht.add hu).continuous,(ht.add hu).bound.trans
    (add_le_add (mul_le_mul_right (show Y ≤ B from le_add_self) _) le_rfl)⟩

end ProductEstimate
end Curvature.Initial.ForcedStrip.Forcing
