import Curvature.Aggregation.GeometricRows.Rows
import Curvature.Aggregation.OrientedGram.AdjointIdentity
import Curvature.Optical.HessianProjection.PhaseAdjoint

/-!
# The canonical coefficient under the cap pairing

For Lemma `st:fd144-1:compact-adjoint`. Two caps are separated, so that `h > 0` for all points of
the slab and all pairs of their frequencies. For compact scalars `f, f'` the symbol `B = iaFff'/λ'`,
the symbol `𝕮 = 𝓑_U B` and each of its rows are jointly continuous and supported on one compact
cylinder. Hence they are absolutely integrable against the Gram weights, on the slab and on every
slice. Integration by parts at each fixed pair and Fubini give `𝒢[B] = 𝒢[𝕮]`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open CapInputs (pairing)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (RegularOn RelOpen amplitude domain phaseOperator regular_of_smooth)
open Optical.NormalData (Event)
open Optical.PhaseSlab (sliceVolume slabVolume)
open OrientedGram (AbsoluteRow CapWeights PairSymbol capPairs oscillation pairing_identity
  slabVolume_mem unit_continuousOn)
open Slab (side)

/-! ### Symbols -/

section Symbols

/-- The symbol `B(q,ω,ω')/(λλ')` of a function of the point and of the two angles. -/
def rowSymbol (B : Event → Sphere → Sphere → ℝ) (q : Event) (z : Space × Space) : ℂ :=
  ((B q (unit z.1) (unit z.2) / (‖z.1‖ * ‖z.2‖) : ℝ) : ℂ)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (f g : Event → Sphere → ℝ)

/-- The symbol `B = iaFff'/λ'`. -/
def inputSymbol (q : Event) (z : Space × Space) : ℂ :=
  amplitude P q (unit z.1) (unit z.2) ‖z.2‖ (fun p => f p (unit z.1)) fun p => g p (unit z.2)

/-- The symbol `𝕮 = 𝓑_U B`. -/
def coefficientSymbol (q : Event) (z : Space × Space) : ℂ :=
  phaseOperator P (unit z.1) (unit z.2) ‖z.1‖ (fun r => amplitude P r (unit z.1) (unit z.2) ‖z.2‖
    (fun p => f p (unit z.1)) fun p => g p (unit z.2)) q

/-- The product of a part of `F` with a derivative of one of the two scalars. -/
def scalarSymbol (i : Fin 4) (j : Fin 3) : Event → Space × Space → ℂ :=
  rowSymbol fun p θ θ' => part P p θ θ' i * scalarRow P p θ θ' (fun r => f r θ) (fun r => g r θ') j

/-- The product of `F` with a derivative of one of the two scalars. -/
def leadingSymbol (j : Fin 3) : Event → Space × Space → ℂ :=
  rowSymbol fun p θ θ' => Canonical.F P p θ θ' *
    scalarRow P p θ θ' (fun r => f r θ) (fun r => g r θ') j

/-- A row with a derivative of a coefficient, multiplied by `ff'`. -/
def slopeSymbol (i : Fin 5) : Event → Space × Space → ℂ :=
  rowSymbol fun p θ θ' => f p θ * g p θ' * slopeRow P p θ θ' i

/-- A quadratic row, multiplied by `ff'`. -/
def quadraticSymbol (i : Fin 9) : Event → Space × Space → ℂ :=
  rowSymbol fun p θ θ' => f p θ * g p θ' * quadraticRow P p θ θ' i

variable {P f g} {K₀ : Set Space} {Q : Set (Space × Space)}
    (hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hd : ∀ q ∈ side J.carrier Space, ∀ z ∈ Q, q ∈ domain P (unit z.1) (unit z.2))
include hQ hd

/-- The angles of the frequencies in `Q`. -/
theorem angles_map : ContinuousOn (fun p : Event × (Space × Space) =>
      (p.1,(unit p.2.1,unit p.2.2))) (side J.carrier Space ×ˢ Q) ∧
    MapsTo (fun p : Event × (Space × Space) => (p.1,(unit p.2.1,unit p.2.2)))
      (side J.carrier Space ×ˢ Q) (pairDomain P) :=
  ⟨continuousOn_fst.prodMk ((unit_continuousOn.comp
      (continuous_fst.comp continuous_snd).continuousOn fun _ hp => (hQ _ hp.2).1).prodMk
        (unit_continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn
          fun _ hp => (hQ _ hp.2).2)),
    fun p hp => hd p.1 hp.1 p.2 hp.2⟩

omit hd in
theorem radii_continuous : ContinuousOn (fun p : Event × (Space × Space) =>
      (‖p.2.1‖ * ‖p.2.2‖)⁻¹) (side J.carrier Space ×ˢ Q) ∧
    ContinuousOn (fun p : Event × (Space × Space) => ‖p.2.2‖⁻¹) (side J.carrier Space ×ˢ Q) := by
  have h₁ : Continuous fun p : Event × (Space × Space) => ‖p.2.1‖ := by fun_prop
  have h₂ : Continuous fun p : Event × (Space × Space) => ‖p.2.2‖ := by fun_prop
  exact ⟨(h₁.mul h₂).continuousOn.inv₀ fun p hp =>
      mul_ne_zero (norm_ne_zero_iff.mpr (hQ _ hp.2).1) (norm_ne_zero_iff.mpr (hQ _ hp.2).2),
    h₂.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.mpr (hQ _ hp.2).2⟩

/-- A function of the angles which is continuous where `h > 0` and zero off the cylinder gives a
symbol of the Gram pairing. -/
theorem rowSymbol_pair {B : Event → Sphere → Sphere → ℝ} (hB : PairContinuous P B)
    (h₀ : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → ∀ θ θ', B q θ θ' = 0) :
    PairSymbol J K₀ Q (rowSymbol B) where
  continuous := by
    obtain ⟨c,m⟩ := angles_map (P := P) hQ hd
    exact Complex.continuous_ofReal.comp_continuousOn
      ((((ContinuousOn.comp hB c m).mul (radii_continuous (J := J) hQ).1)).congr
        fun _ _ => div_eq_mul_inv _ _)
  off q hq hq' z _ := by rw [rowSymbol,h₀ q hq hq',zero_div,Complex.ofReal_zero]

variable (hf : P.JointFunction f) (hg : P.JointFunction g) (hK : IsClosed K₀)
    (h₀ : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
include hf hg h₀

omit hQ hd hf hg h₀ in
/-- A pair symbol depends only on its values on the slab and on the pairs in `Q`. -/
theorem pair_congr {B B' : Event → Space × Space → ℂ} (hB : PairSymbol J K₀ Q B)
    (h : ∀ q ∈ side J.carrier Space, ∀ z ∈ Q, B' q z = B q z) : PairSymbol J K₀ Q B' where
  continuous := hB.continuous.congr fun p hp => h p.1 hp.1 p.2 hp.2
  off q hq hq' z hz := (h q hq z hz).trans (hB.off q hq hq' z hz)

theorem inputSymbol_pair : PairSymbol J K₀ Q (inputSymbol P f g) := by
  have ha : PairContinuous P fun p θ _ => Canonical.a P p θ :=
    ((PairField.left (P := P) PhaseSlab.joint_b).pair (P := P)).inv₀ fun w hw =>
      (P.b_pos hw.1.1 (mem_univ _)).ne'
  have hF : PairContinuous P (Canonical.F P) :=
    (continuousOn_finsetSum Finset.univ fun i _ => part_continuous P i).congr
      fun w _ => part_sum P w.1 w.2.1 w.2.2
  have hB : PairContinuous P fun p θ θ' =>
      Canonical.a P p θ * Canonical.F P p θ θ' * f p θ * g p θ' :=
    ((ha.mul hF).mul (PairField.left hf).pair).mul (PairField.right hg).pair
  obtain ⟨c,m⟩ := angles_map (P := P) hQ hd
  have e (q : Event) (z : Space × Space) : inputSymbol P f g q z = Complex.I *
      ((Canonical.a P q (unit z.1) * Canonical.F P q (unit z.1) (unit z.2) * f q (unit z.1) *
        g q (unit z.2) * ‖z.2‖⁻¹ : ℝ) : ℂ) := by
    simp only [inputSymbol,amplitude]
    push_cast
    ring
  refine ⟨?_,fun q hq hq' z _ => ?_⟩
  · refine ((continuousOn_const (c := Complex.I)).mul (Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.comp hB c m).mul (radii_continuous (J := J) hQ).2))).congr fun p _ => ?_
    exact e p.1 p.2
  · rw [e,h₀ q hq hq']
    simp

include hK

theorem scalarSymbol_pair (i : Fin 4) (j : Fin 3) : PairSymbol J K₀ Q (scalarSymbol P f g i j) := by
  refine rowSymbol_pair hQ hd ((part_continuous P i).mul (scalarRow_continuous P hf hg j))
    fun q hq hq' θ θ' => mul_eq_zero_of_right _ ?_
  have h₁ : (diff J (fun r => f r θ) q : ℝ × Space →L[ℝ] ℝ) = 0 :=
    OrientedGram.derivative_off hK (fun r hr hr' => h₀ r hr hr' θ) hq hq'
  have h₂ := h₀ q hq hq' θ
  have h₃ (X : ℝ × Space) : (diff J (fun r => f r θ) q) X = 0 :=
    (DFunLike.congr_fun h₁ X).trans rfl
  fin_cases j
  · exact mul_eq_zero_of_left (h₃ _) _
  · change -(_ * _ * _ / _) = (0:ℝ)
    rw [h₃,mul_zero,zero_mul,zero_div,neg_zero]
  · exact div_eq_zero_iff.mpr (Or.inl (mul_eq_zero_of_left h₂ _))

theorem leadingSymbol_pair (j : Fin 3) : PairSymbol J K₀ Q (leadingSymbol P f g j) :=
  pair_congr (PairSymbol.sum fun i => scalarSymbol_pair hQ hd hf hg hK h₀ i j) fun q _ z _ => by
    simp only [leadingSymbol,scalarSymbol,rowSymbol]
    rw [← Complex.ofReal_sum,← Finset.sum_div,← Finset.sum_mul,← part_sum]

omit hK in
theorem slopeSymbol_pair (i : Fin 5) : PairSymbol J K₀ Q (slopeSymbol P f g i) :=
  rowSymbol_pair hQ hd (((PairField.left hf).pair.mul (PairField.right hg).pair).mul
    (slopeRow_continuous P i)) fun q hq hq' θ _ =>
      mul_eq_zero_of_left (mul_eq_zero_of_left (h₀ q hq hq' θ) _) _

omit hK in
theorem quadraticSymbol_pair (i : Fin 9) : PairSymbol J K₀ Q (quadraticSymbol P f g i) :=
  rowSymbol_pair hQ hd (((PairField.left hf).pair.mul (PairField.right hg).pair).mul
    (quadraticRow_continuous P i)) fun q hq hq' θ _ =>
      mul_eq_zero_of_left (mul_eq_zero_of_left (h₀ q hq hq' θ) _) _

omit hK h₀ in
/-- `𝕮` is the sum of all rows, each divided by `λλ'`. -/
theorem coefficientSymbol_sum {q : Event} (hq : q ∈ side J.carrier Space) {z : Space × Space}
    (hz : z ∈ Q) : coefficientSymbol P f g q z =
      (∑ i, ∑ j, scalarSymbol P f g i j q z) + ∑ i, slopeSymbol P f g i q z +
        ∑ i, quadraticSymbol P f g i q z := by
  have h (θ θ' : Sphere) {φ : Event → Sphere → ℝ} (hφ : P.JointFunction φ) (α : Sphere) :
      RegularOn Space J 1 (fun p => φ p α) (domain P θ θ') :=
    regular_of_smooth (PhaseSlab.joint_slab hφ (mem_univ α)) 1 _
  have n₁ := norm_ne_zero_iff.mpr (hQ z hz).1
  have n₂ := norm_ne_zero_iff.mpr (hQ z hz).2
  have e := rows_sum P (hd q hq z hz) (h _ _ hf (unit z.1)) (h _ _ hg (unit z.2)) n₁ n₂
  have n₃ : (‖z.1‖ * ‖z.2‖ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr n₁) (Complex.ofReal_ne_zero.mpr n₂)
  refine (eq_div_of_mul_eq n₃ ((mul_comm _ _).trans e)).trans ?_
  simp only [scalarSymbol,slopeSymbol,quadraticSymbol,rowSymbol]
  rw [← Complex.ofReal_mul,← Complex.ofReal_div]
  simp only [← Complex.ofReal_sum,← Complex.ofReal_add,add_div,Finset.sum_div]

theorem coefficientSymbol_pair : PairSymbol J K₀ Q (coefficientSymbol P f g) :=
  pair_congr (((PairSymbol.sum fun i => PairSymbol.sum fun j =>
      scalarSymbol_pair hQ hd hf hg hK h₀ i j).add
        (PairSymbol.sum fun i => slopeSymbol_pair hQ hd hf hg h₀ i)).add
          (PairSymbol.sum fun i => quadraticSymbol_pair hQ hd hf hg h₀ i))
    fun _ hq _ hz => coefficientSymbol_sum hQ hd hf hg hq hz

end Symbols

end Curvature.Aggregation.GeometricRows
