import Curvature.Initial.ForcedStrip.SecondNormal.Derivatives.Products
import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.Gradient
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Contractions
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Angular

/-!
# Integrating the derivatives of the normal row and trace

For `st:initial-angular:Z-bounds`, pair the fourth strip norms
when derivatives hit N or W. Only the derivative of Z requires a
mixed fourth norm with a uniform leaf fourth norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times length)
open Norms (timeMeasure timeSup leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize kArray)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace Derivatives

def rowCost (L C M : ℝ≥0∞) := 2 * (2 * (C*C + 8*(L*C)*C) + L*M + 2*L*M)
def traceCost (L C M : ℝ≥0∞) :=
  2 * (24*L + 2 * (L*C*C + L*C*C + L*C*C) + 2 * (L*M + L*L*M + 2*L*M))

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

variable {f b : Ambient → ℝ} {a c : ℝ≥0∞}
local notation "W" => F.W w g d
local notation "D" => F.T₁ w g d
local notation "T" => F.T₂ w g d
local notation "m" => normalForm F g w T
local notation "h" => VectorTrace.trace g T
local notation "K" => kArray k
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal (First.constant CL)
local notation "L" => ENNReal.ofReal CL
local notation "M" => ENNReal.ofReal (multiplierCost CL)
local notation "Y" => (1 + F.Z₂ w g d)
local notation "R" => (δ * Y)
local notation "A" => F.A₂ w g d
local notation "dD" => F.tensorDLength g w D
local notation "dW" => F.vectorDLength g w W
local notation "k₀" => magnitude g K
local notation "u" => vectorSize g W

theorem twice (he : Estimate F g w 2 f c) :
    Estimate F g w 2 (fun x => 2 * f x) (2*c) := by
  simpa only [Nat.cast_ofNat] using he.scale 2

include H in
theorem pair_four (hf : Estimate F g w 4 f (a*δ)) (hu : Estimate F g w 4 b (c*δ)) :
    Estimate F g w 2 (fun x => f x * b x) (a * c * δ) := by
  have hh := hf.product hu
  have h₀ : δ ≤ 1 := ENNReal.ofReal_le_one.mpr H.ambient.unit
  exact ⟨hh.continuous,hh.bound.trans
    ((mul_le_mul_right (mul_le_of_le_one_right zero_le h₀) _).trans_eq (by ring))⟩

theorem over_Z (F : Phase) (g : Field) (d : Direction w)
    (he : Estimate F g w 2 f (c*δ)) :
    Estimate F g w 2 f (c*(δ * (1 + F.Z₂ w g d))) :=
  ⟨he.continuous,he.bound.trans (mul_le_mul_right (le_mul_of_one_le_right
    zero_le le_self_add) _)⟩

include H hε

theorem times_W (hf : Estimate F g w 2 f (a*δ)) :
    Estimate F g w 2 (fun x => f x * u x) (a * C * δ) := by
  have he := hf.right (W_continuous H d)
  exact ⟨he.continuous,he.bound.trans
    ((mul_le_mul_right (First.estimate H hε d).normal _).trans_eq (by ring))⟩

theorem dW_four : Estimate F g w 4 dW (C*δ) :=
  SecondLapse.Factors.W_four H (First.estimate H hε d)

theorem dD_two : Estimate F g w 2 dD (C*δ) :=
  ⟨FirstNormal.Bulk.full_tensor H (H.inverse.regular_T₁ H.ambient d),
    le_add_self.trans (First.estimate H hε d).theta⟩

theorem D_four : Estimate F g w 4 (magnitude g D) (8*(L*C)*δ) := by
  have he := SecondLapse.Factors.T₁_strip_four H (First.small H.ambient.constant hε)
    (First.estimate H hε d)
  exact ⟨he.continuous,he.bound.trans_eq (by ring)⟩

theorem row :
    stripLp F g w 2 (F.tensorPLength g w m) ≤ rowCost L C M * R := by
  have hd := over_Z F g d (times_W H hε d (dD_two H hε d))
  have hv := over_Z F g d (pair_four H (D_four H hε d) (dW_four H hε d))
  have ht := FirstNormal.Bulk.theta_derivative H w
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)] at ht
  have hz := times_Z H hε d ht
  have hu := derivative_theta H hε d
  have hn : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have he := twice (((twice (hd.add hv hn)).add hz hn).add hu hn)
  refine (he.compare (v := F.tensorPLength g w m) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx => dm_le H d hx)).trans_eq ?_
  unfold rowCost
  ring

theorem trace_bound :
    stripLp F g w 2 (vectorSize g (F.dP g w h)) ≤ traceCost L C M * (A + R) := by
  have hw := dw_two H (First.small H.ambient.constant hε) d
  have hk := FirstNormal.Bulk.k_four H w
  have hd := Forcing.First.dk_two H w
  have hn := FirstNormal.Bulk.dN_four H w
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)] at hk hd hn
  have hdw := over_Z F g d (times_W H hε d (times_W H hε d hd))
  have hkw := over_Z F g d (times_W H hε d (pair_four H hk (dW_four H hε d)))
  have hdz := times_Z H hε d hd
  have hkz := times_Z H hε d (pair_four H hk hn)
  have hz := derivative_k H hε d
  have ht : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have h₁ := twice ((hdw.add hkw ht).add hkw ht)
  have h₂ := twice ((hdz.add hkz ht).add hz ht)
  have he := twice ((hw.add h₁ ht).add h₂ ht)
  refine (he.compare (v := vectorSize g (F.dP g w h)) (fun _ _ => Real.sqrt_nonneg _) ?_).trans ?_
  · intro y hy
    refine (dh_le H d hy).trans_eq ?_
    rw [mul_right_comm (k₀ y) (u y) (dW y)]
  · unfold traceCost
    have hu : A ≤ A+R := le_self_add
    have hr : R ≤ A+R := le_add_self
    calc
      _ = 2 * (24*L*A + 2 * ((L*C*C + L*C*C + L*C*C)*R) +
          2 * ((L*M + L*L*M + 2*L*M)*R)) := by ring
      _ ≤ 2 * (24*L*(A+R) + 2 * ((L*C*C + L*C*C + L*C*C)*(A+R)) +
          2 * ((L*M + L*L*M + 2*L*M)*(A+R))) := by gcongr
      _ = _ := by ring

end Derivatives
end Curvature.Initial.ForcedStrip.SecondNormal
