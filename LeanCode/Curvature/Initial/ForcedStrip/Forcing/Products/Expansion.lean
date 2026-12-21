import Curvature.Initial.ForcedStrip.Forcing.Products.Pair
import Curvature.Initial.ForcedStrip.Forcing.Products.Scalar
import Curvature.Initial.ForcedStrip.Forcing.Velocity.Basic

/-!
# Covariant expansion of the derivative of P

Lemma 49.16 (`st:initial-angular:r-forcing`). Replace the angular
traces by actual tensor contractions before taking the derivative.
The final slot of the last k term is left free for substitution
of the normal velocity identity.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Products

variable {A : Ambient → Two} {Y Z : Ambient → Ambient}

def tested (A : Ambient → Two) (Y Z : Ambient → Ambient) (x : Ambient) :=
  covTwo (A x) (Y x) (Z x)

def rate (F : Phase) (g : Field) (w : Sphere) (A : Ambient → Two)
    (Y Z : Ambient → Ambient) (x V : Ambient) :=
  covTwo (F.tensorN g w A x) (Y x) (Z x) +
    covTwo (A x) (F.vectorN g w Y x) (Z x) + covTwo (A x) (Y x) V

def tr (G : Mat 3) (A : Two) :=
  ∑ i, covTwo A (frame G i) (frame G i)

theorem regular_tested (hA : Regular (F.S w) A) (hy : Regular (F.S w) Y)
    (hz : Regular (F.S w) Z) :
    Regular (F.S w) (tested A Y Z) :=
  ((hA.post covTwoL.contDiff).apply hy).apply hz

include H

theorem N_tested (hx : x ∈ F.S w) (hA : Regular (F.S w) A)
    (hy : Regular (F.S w) Y) (hz : Regular (F.S w) Z) :
    Dₙ (tested A Y Z) x = rate F g w A Y Z x (F.vectorN g w Z x) := by
  rw [F.nScalar_eq H.ambient.data.positive]
  exact FirstNormal.covTwo_product hA hy hz hx g (N x)

theorem N_trace (hx : x ∈ F.S w) (hA : Regular (F.S w) A) :
    Dₙ (VectorTrace.trace g A) x = tr (g x) (F.tensorN g w A x) := by
  rw [F.nScalar_eq H.ambient.data.positive,J_trace_ambient H hA hx]
  simp only [J_pair H]
  rfl

theorem trace_first (hx : x ∈ F.inside w) :
    VectorTrace.trace g T x = F.H₁ w g d x :=
  (FirstNormal.h_eq H d hx.1).trans (H.normalize_mean d hx).1.symm

omit H in
theorem trace_theta (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :
    VectorTrace.trace g (F.thetaArray g w) x = F.H g w x := by
  simp only [VectorTrace.trace,covTwo_theta,Phase.thetaForm_apply,Phase.H]

theorem pair_actual (hx : x ∈ F.inside w) :
    VectorTrace.trace g (partialPair g θ T) x =
      Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x := by
  rw [pair_trace,pair_frame (H.ambient.data.positive x)]
  simp only [FirstNormal.T_apply H d hx,covTwo_theta,Phase.thetaForm_apply,Phase.pairTwo]

section
variable (F : Phase) (g k : Field) (w : Sphere) (d : Direction w)
def model (x : Ambient) :=
  value (F.a g w x)⁻¹ (h F g w d x)
    (tested (F.thetaArray g w) (F.W w g d) (F.dP g w (F.a g w)) x)
    (VectorTrace.trace g (F.T₁ w g d) x) (F.q g w x) (VectorTrace.trace g (F.thetaArray g w) x)
    (VectorTrace.trace g (partialPair g (F.thetaArray g w) (F.T₁ w g d)) x)
    (tested (kArray k) (F.alpha g w) (F.W w g d) x)
    (tested (kArray k) (F.N g w) (F.vectorN g w (F.W w g d)) x)
end

theorem model_eq (hx : x ∈ F.inside w) : model F g k w d x = P F g k w d x := by
  rw [model,pair_actual H d hx,trace_first H d hx,trace_theta]
  simp only [tested,covTwo_theta,Phase.thetaForm_apply,FirstNormal.covTwo_k,field,value,P]

def expanded (x V : Ambient) :=
  strong (a x)⁻¹ (h F g w d x) (tested θ W p x) (F.H₁ w g d x) (q x) (F.H g w x)
    (-((a x)⁻¹)^2 * q x) (form (g x) (U x) (p x) + form (g x) (W x) (F.vectorN g w p x))
    (rate F g w θ W p x (F.vectorN g w p x))
    (tr (g x) (F.tensorN g w T x)) (tr (g x) (F.tensorN g w θ x))
    (pair (g x) (F.tensorN g w θ x) (T x) + pair (g x) (θ x) (F.tensorN g w T x))
    (rate F g w (kArray k) α W x (U x)) (rate F g w (kArray k) N U x V)

theorem raw (hx : x ∈ F.inside w) :
    Dₙ (P F g k w d) x = expanded (F := F) (g := g) (k := k) d x (F.vectorN g w U x) -
      (a x)⁻¹ * F.H₁ w g d x * Dₙ q x := by
  have he : P F g k w d =ᶠ[𝓝 x] model F g k w d :=
    ((F.open_inside w).eventually_mem hx).mono fun _ hz => (model_eq H d hz).symm
  have ha : ContDiffOn ℝ ∞ (fun z => (a z)⁻¹) (F.S w) := ((H.inverse.joint_a H.ambient).restrict w).smooth.inv
    (fun z hz => (H.inverse.a_pos H.ambient.data.positive w hz).ne')
  have ht := H.inverse.regular_T₁ H.ambient d
  have hs := (H.inverse.joint_thetaArray H.ambient).restrict w
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hp := (H.inverse.joint_dP_a H.ambient).restrict w
  have hα := (H.inverse.joint_alpha H.ambient).restrict w
  have hu := regular_U H d
  have hk := (JointRegular.fixed (F := F) (FirstNormal.smooth_kArray H)).restrict w
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hd {f : Ambient → ℝ} (hf : Regular (F.S w) f) :=
    hf.smooth.differentiableOn (by simp) x hx.1
  have h₀ := derivative H hx (ha.differentiableOn (by simp) x hx.1)
    (hd (regular_h H d)) (hd (regular_tested hs hw hp)) (hd (regular_trace H ht))
    (hd hq) (hd (regular_trace H hs)) (hd (regular_trace H (regular_partial H hs ht)))
    (hd (regular_tested hk hα hw)) (hd (regular_tested hk hn hu))
  rw [N_inv H hx,h_normal H d hx.1,N_tested H hx.1 hs hw hp,N_trace H hx.1 ht,
    N_trace H hx.1 hs,N_pair H hs ht hx.1,N_tested H hx.1 hk hα hw,
    N_tested H hx.1 hk hn hu,trace_first H d hx,trace_theta] at h₀
  exact (N_congr H he).trans h₀

end Products
end Curvature.Initial.ForcedStrip.Forcing
