import Curvature.Initial.FarPacket.Profile
import Curvature.Initial.CompactDefect
import Curvature.Initial.ScalarFreeze.Cap

/-!
# The low ball and every subcritical band

The comparison radius is independent of the geometric input.
Both the amplitude remainder and the background are bounded by
the profile size. The phase defect is bounded separately.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε B c Λ : ℝ} (D : Input P ε) (W : Word)

open CompactDefect (Data)
open ScalarAssembly (extended)

theorem close (x : Space) (w : Sphere) :
    |D.u (x,w) - ⟪x,w.val⟫| ≤ 3 * P.C * ε := by
  let G := fun w => Bounds.deviation D.u (x,w)
  have he : |D.u (x,w) - ⟪x,w.val⟫| = Coercivity.size G 0 w := by
    rw [Coercivity.size,Coercivity.square,Fintype.sum_subsingleton _ (fun i => Fin.elim0 i),
      Coercivity.jet_zero,Real.sqrt_sq_eq_abs]
    rfl
  rw [he]
  have hp := P.pos
  have ht := D.size.1
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 3 * P.C * ε)).mp
  have hh : ENNReal.ofReal (Coercivity.size G 0 w) ≤ ScalarAssembly.roundC2 G :=
    (le_iSup (fun v => ENNReal.ofReal (Coercivity.size G 0 v)) w).trans
      (Finset.single_le_sum (f := fun k => ⨆ v, ENNReal.ofReal (Coercivity.size G k v))
        (fun _ _ => bot_le) (Finset.mem_range.mpr (by decide)))
  exact hh.trans ((le_iSup (fun y => ScalarAssembly.roundC2 (fun z =>
    Bounds.deviation D.u (y,z))) x).trans (le_self_add.trans D.comparison.close))

def defect : Data where
  p := D.u
  b₀ := bg W
  r := rem D W
  Q := 3 * P.C * ε
  phase := D.phase.smooth.continuous.measurable
  background := ⟨(symbol D W).background.comp measurable_snd,_,(symbol D W).nonneg,
    fun z => (symbol D W).base z.2⟩
  error := ⟨(symbol D W).remainder,_,(symbol D W).nonneg,(symbol D W).value⟩
  affine x hx w := sub_eq_zero.mp (D.comparison.affine x
    (le_of_not_gt fun h => hx (mem_closedBall_zero_iff.mpr h.le)) w)
  off x hx := (symbol D W).exterior x (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx))
  close := close D

theorem defect_T (hb : Bounded (amplitude D W)) (f : Bounds.D) :
    D.phase.T plus hb f = (defect D W).T f := by
  change Bounds.integral (Inversion.p D.u plus) (amplitude D W) f.val =
    Bounds.integral D.u (CapSupply.amplitude (bg W) (rem D W)) f.val
  rw [symbol_eq,Inversion.p,Optical.NormalData.signed_plus]

private theorem sup_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} {M : ℝ} (hm : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M) :
    (eLpNorm f ⊤ μ).toReal ≤ M := by
  have hh : eLpNorm f ⊤ μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    exact essSup_le_of_ae_le _ (.of_forall fun x => by
      dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h x))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hm)

def lowCost (P : Parameters) (W : Word) (R : ℝ) :=
  normalization * √(4*π * volume.real CompactDefect.K) *
    (R^(3/2:ℝ) * cost P W / √3 + R^(5/2:ℝ) * cost P W * 1 / √5) + cost P W

theorem low {R : ℝ} (hR : 0 < R) (hb : Bounded (amplitude D W))
    {f : Bounds.D} (hf : BallSupport f R) :
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (lowCost P W R * W.V ε) * ‖f.val‖ₑ := by
  have hu : (defect D W).backgroundNorm ≤ cost P W * W.V ε :=
    sup_le (symbol D W).nonneg (symbol D W).base
  have hr : (defect D W).remainderNorm ≤ cost P W * W.V ε :=
    sup_le (symbol D W).nonneg (symbol D W).value
  have hq : (defect D W).Q ≤ 1 := by
    change 3 * P.C * ε ≤ 1
    linarith only [D.bound]
  have hn := ScalarAssembly.normalization_pos
  have hp := (symbol D W).nonneg
  have h0 := (defect D W).background_nonneg
  have h1 := (defect D W).nonneg
  rw [defect_T D W hb]
  refine ((defect D W).bound hR hf).2.2.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal ?_) _)
  rw [CompactDefect.Data.cost]
  have he : normalization * √(4*π * volume.real CompactDefect.K) *
      (R^(3/2:ℝ) * (cost P W * W.V ε) / √3 +
        R^(5/2:ℝ) * (cost P W * W.V ε) * 1 / √5) + cost P W * W.V ε =
      lowCost P W R * W.V ε := by unfold lowCost; ring
  rw [← he]
  gcongr

end Curvature.Initial.FarPacket
