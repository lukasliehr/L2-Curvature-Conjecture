import Curvature.Optical.CapProducts.WeightedSources.Signed
import Curvature.TransportCap.AbsoluteTransport

/-!
# The own derivative in terms of the bare cap

Lemma `st:fd136-5:weighted-sources`. For cut weights `G = b^a f_p` the source norm of the integral
`A^ν_{(LG)w^{⊗k}}h` is at most `C e_p (R_k + (B₁c_*)^kγ)` with the ray norm `R_k` of the bare
integral `A^ν_{w^{⊗k}}h`. This is the integrated source estimate of the transport cap at the radial
exponent zero, for the localizer ι and the size η. The label density has the bounds `1/4` and four,
which costs a factor two in each of the two norms.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.BufferSlab Buffer.FixedData

variable {q : RayChoices} {S η : ℝ}

/-- The cut weight `G = b^a f_p`. -/
def weightSymbol (D : FixedData q.toFixedChoices S η) (a : ℝ) (n : ℕ) (p : ℝ × Space)
    (θ : Sphere) : ℝ := D.b p θ ^ a * cutSymbol D n p θ

theorem weightSymbol_smooth (D : FixedData q.toFixedChoices S η) (a : ℝ) (n : ℕ) :
    D.phase.JointFunction (weightSymbol D a n) := joint_mul (joint_power a) (joint_cut 0 n)

/-- The derivative of the cut weight along the own generators is the first of the three derivatives
of the cut symbol. -/
theorem weight_derived (D : FixedData q.toFixedChoices S η) (hη : η ≤ 1/64) (a : ℝ) (n : ℕ) :
    ownDeriv D (weightSymbol D a n) ∈
      (raySlab D.toFixedInput).derived (rayLocalizer D.toFixedInput hη) a n := by
  refine .inl (funext fun p => funext fun θ => ?_)
  have h1 : (fun p => weightSymbol D a n p θ) = fun p => (raySlab D.toFixedInput).b p θ ^ a *
      (raySlab D.toFixedInput).symbol (rayLocalizer D.toFixedInput hη) n p θ :=
    funext fun p => congrArg (D.b p θ ^ a * ·) (cutSymbol_eq D n p θ)
  exact congrArg (fun f : ℝ × Space → ℝ => AngularGeometry.NormalSlab.diff
    (Time.Domain.closedInterval D.pos) f p (D.phase.L p θ)) h1

/-- Lemma `st:fd136-5:weighted-sources`. The constants depend only on the ray choices and the finite
set of exponents. The assertion holds also if the ray norm of the bare integral is infinite. -/
theorem weighted_sources (q : RayChoices) (F : Finset ℝ) : ∃ C B₁ : ℝ, 1 ≤ C ∧
    6*q.H*Real.exp (5*q.Hray) ≤ B₁ ∧ ∀ {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData),
      η ≤ 1/64 → ∀ a ∈ F, ∀ n k : ℕ,
        D.srcNorm D.ν (fun p => ‖E.op _ (D.tensor k fun p θ =>
          ((ownDeriv D.toFixedData (weightSymbol D.toFixedData a n) p θ : ℝ) : ℂ)) p‖ₑ) ≤
        ENNReal.ofReal (C * cutSize D.toFixedData n) *
          (D.rayNorm D.ν (fun p => ‖E.op _ (D.tensor k fun _ _ => 1) p‖ₑ) +
            ENNReal.ofReal ((B₁ * D.cs)^k * E.γ)) := by
  obtain ⟨C,hC,H⟩ := TransportCap.Cap.transport_absolute (comparison q) (slopeBound q) q.Cexc
    q.one_le_Cexc F
  refine ⟨4*C,max (comparison q) (6*q.H*Real.exp (5*q.Hray)),by linarith,le_max_right _ _,
    fun {S η} D E hη a ha n k => ?_⟩
  have hK := comparison_pos q
  have hcs := D.cs_mem.1
  have hs := cutSize_pos D.toFixedData n
  let c := rayCap D.toFixedData E
  let e := rayFrame D.toFixedData
  let G := ownDeriv D.toFixedData (weightSymbol D.toFixedData a n)
  have h1 : c.one (c.signed e 0 k G) ≤ ENNReal.ofReal (C * cutSize D.toFixedData n) *
      (c.R (c.signed e 0 k fun _ _ => 1) + ENNReal.ofReal ((comparison q * D.cs)^k * c.γ)) :=
    (H (raySlab D.toFixedInput) c (rayLocalizer D.toFixedInput hη) (ray_first D E) (ray_test D E)
      a ha n k 0 (by simp) G (weight_derived D.toFixedData hη a n)).2 e
  have h2 : D.srcNorm D.ν (fun p => ‖E.op _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p‖ₑ) ≤
      2 * c.one (c.signed e 0 k G) := by
    refine le_trans (rayMixed_congr (fun p hp => ?_) 2 1).le
      (label_norms D.charts (c.signed e 0 k G) (comparison_le q).1 (ν := D.ν)).2.2
    exact congrArg enorm (signed_op E (smooth_amplitude
      (ownDeriv_smooth (weightSymbol_smooth D.toFixedData a n)) k) ⟨hp,mem_univ _⟩).symm
  have h3 : c.R (c.signed e 0 k fun _ _ => 1) ≤
      2 * D.rayNorm D.ν (fun p => ‖E.op _ (D.tensor k fun _ _ => 1) p‖ₑ) := by
    refine (label_norms D.charts (c.signed e 0 k fun _ _ => 1) (comparison_le q).1
      (ν := D.ν)).1.trans_eq (congrArg (2 * ·) (rayMixed_congr (fun p hp => ?_) 2 ⊤))
    have h4 : D.Amplitude (D.tensor k fun _ _ => (((1:ℝ)) : ℂ)) :=
      (Symbol.one (D := D.toFixedData) (F := F)).tensor_amplitude k
    refine congrArg enorm ((signed_op E h4 ⟨hp,mem_univ _⟩).trans ?_)
    simp only [Complex.ofReal_one]
  refine h2.trans ?_
  have h5 : ENNReal.ofReal ((comparison q * D.cs)^k * c.γ) ≤ 2 * ENNReal.ofReal
      ((max (comparison q) (6*q.H*Real.exp (5*q.Hray)) * D.cs)^k * E.γ) := by
    have h6 : (comparison q * D.cs)^k * c.γ ≤
        (max (comparison q) (6*q.H*Real.exp (5*q.Hray)) * D.cs)^k * E.γ := by
      rw [rayCap_γ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hcs.le) k) E.γ_nonneg
    exact (ENNReal.ofReal_le_ofReal h6).trans (le_mul_of_one_le_left' one_le_two)
  calc 2 * c.one (c.signed e 0 k G) ≤ 2 * (ENNReal.ofReal (C * cutSize D.toFixedData n) *
        (2 * D.rayNorm D.ν (fun p => ‖E.op _ (D.tensor k fun _ _ => 1) p‖ₑ) + 2 * ENNReal.ofReal
          ((max (comparison q) (6*q.H*Real.exp (5*q.Hray)) * D.cs)^k * E.γ))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by
        rw [mul_assoc 4 C,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
        ring

end Curvature.Optical.CapProducts
