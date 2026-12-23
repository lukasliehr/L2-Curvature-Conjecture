import Curvature.Aggregation.CompactNormal.Commutator
import Curvature.Aggregation.GeometricRows.Symbols
import Curvature.Aggregation.PreparedPair.Rows

/-!
# The rows of the normal seed

For Lemma `st:fm144-3:compact-normal`. The numerator
`(Lf+Vf+qNf)G + fL'G + C_q fG` of the second adjoint with `G = N'f'` and
`C_q = τ' + d - χ(V,V)/q + (ζ+k₁)(V) + qk(N,N)` is distributed. This gives nine rows over `q`, each
divided by `λλ'`, and one endpoint row `fG/(λλ'q)`. All rows are continuous where `s < 1` and vanish
off the cylinder of the cutoff, so they are symbols of the Gram pairing.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open Dispersive.Rays (joint_diff joint_L joint_N)
open GeometricRows
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (V chi domain k₁ nonaffinity normalSlope q seedBulk zeta)
open Optical.NormalData (Event)
open Optical.PhaseSlab (tau)
open OrientedGram (PairSymbol derivative_off)
open PreparedPair (normalSymbol)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)

/-! ### The rows for two angles -/

section Point

variable (f g : Event → ℝ) (p : Event) (θ θ' : Sphere)

/-- The nine summands of the numerator over `q` with `G = N'g`, in the order `(Lf)G`, `(Vf)G`,
`q(Nf)G`, `fL'G` and the five terms of `C_q fG`. -/
def normalRow : Fin 9 → ℝ :=
  ![diff J f p (P.L p θ) * normalSlope P g θ' p / q P p θ θ',
    diff J f p ((0:ℝ),V P p θ θ') * normalSlope P g θ' p / q P p θ θ',
    normalSlope P f θ p * normalSlope P g θ' p,
    f p * diff J (normalSlope P g θ') p (P.L p θ') / q P p θ θ',
    tau P p θ' * (f p * normalSlope P g θ' p) / q P p θ θ',
    nonaffinity P p θ * (f p * normalSlope P g θ' p) / q P p θ θ',
    -(chi P p θ (V P p θ θ') (V P p θ θ') * (f p * normalSlope P g θ' p) / q P p θ θ' ^ 2),
    (zeta P p θ (V P p θ θ') + k₁ P p θ (V P p θ θ')) * (f p * normalSlope P g θ' p) /
      q P p θ θ',
    D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ) * (f p * normalSlope P g θ' p)]

/-- The endpoint row `fG/q`. -/
def endRow : ℝ := f p * normalSlope P g θ' p / q P p θ θ'

variable {p θ θ'}

/-- The rows are the summands of `[(Lf+Vf+qNf)G + fL'G + C_q fG]/q`. -/
theorem normalRow_sum (hq : q P p θ θ' ≠ 0) :
    seedBulk P f g p θ θ' / q P p θ θ' = ∑ i, normalRow P f g p θ θ' i := by
  simp only [normalRow,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton,Matrix.cons_val_fin_one]
  rw [seedBulk,Canonical.seedRate]
  field_simp
  ring

end Point

/-! ### Continuity -/

section Continuity

variable {f g : Event → Sphere → ℝ} (hf : P.JointFunction f) (hg : P.JointFunction g)

include hg in
/-- `N'g` is jointly smooth. -/
theorem slope_joint : P.JointFunction fun p θ => normalSlope P (fun r => g r θ) θ p :=
  joint_diff hg joint_N

include hf hg

theorem normalRow_continuous (i : Fin 9) : PairContinuous P fun p θ θ' =>
    normalRow P (fun r => f r θ) (fun r => g r θ') p θ θ' i := by
  have hs := pairDomain_subset P
  have hq := inverse_q P
  have v := (field_V P).value.mono hs
  have f₀ := (PairField.left hf).pair (P := P)
  have g₀ := (PairField.right (slope_joint P hg)).pair (P := P)
  have fg := f₀.mul g₀
  have dv {A : Event → Sphere → Sphere → ℝ} (hA : PairContinuous P A) :
      PairContinuous P fun p θ θ' => A p θ θ' / q P p θ θ' :=
    (hA.mul hq).congr fun _ _ => div_eq_mul_inv _ _
  have hz : PairContinuous P fun p θ θ' => zeta P p θ (V P p θ θ') :=
    ((PairField.left (joint_zetaForm P)).value.mono hs).clm_apply v
  have hk : PairContinuous P fun p θ θ' => k₁ P p θ (V P p θ θ') := by
    refine (((PairField.left (joint_kappa P)).value.mono hs).clm_apply v).congr fun w _ => ?_
    change _ = (P.jet w.1 w.2.1).k (P.N w.1 w.2.1) (P.proj w.1 w.2.1 (0,V P w.1 w.2.1 w.2.2))
    rw [PhaseSlab.proj_slice]
    rfl
  have hc : PairContinuous P fun p θ θ' => chi P p θ (V P p θ θ') (V P p θ θ') :=
    (((PairField.left (joint_chiForm P)).value.mono hs).clm_apply v).clm_apply v
  have n := (field_N P).value.mono hs
  have hkn : PairContinuous P fun p θ _ =>
      D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ) :=
    (((field_k P).value.mono hs).clm_apply n).clm_apply n
  fin_cases i
  · exact dv (((PairField.left (joint_diff hf joint_L)).pair (P := P)).mul g₀)
  · exact dv (((PairField.left hf).along hs (continuousOn_const.prodMk v)).mul g₀)
  · exact ((PairField.left (slope_joint P hf)).pair (P := P)).mul g₀
  · exact dv (f₀.mul ((PairField.right (joint_diff (slope_joint P hg) joint_L)).pair (P := P)))
  · exact dv (((PairField.right (PhaseSlab.joint_tau P)).pair (P := P)).mul fg)
  · exact dv (((PairField.left Dispersive.Rays.joint_d).pair (P := P)).mul fg)
  · exact ((hc.mul fg).mul (hq.pow 2)).neg.congr fun _ _ => congrArg Neg.neg (by
      rw [div_eq_mul_inv,← inv_pow]
      rfl)
  · exact dv ((hz.add hk).mul fg)
  · exact hkn.mul fg

theorem endRow_continuous : PairContinuous P fun p θ θ' =>
    endRow P (fun r => f r θ) (fun r => g r θ') p θ θ' :=
  ((((PairField.left hf).pair (P := P)).mul ((PairField.right (slope_joint P hg)).pair
    (P := P))).mul (inverse_q P)).congr fun _ _ => div_eq_mul_inv _ _

end Continuity

/-! ### The symbols -/

section Symbols

variable (f g : Event → Sphere → ℝ)

/-- The rows of the bulk, each divided by `λλ'`. -/
def bulkSymbol (i : Fin 9) : Event → Space × Space → ℂ :=
  rowSymbol fun p θ θ' => normalRow P (fun r => f r θ) (fun r => g r θ') p θ θ' i

/-- The endpoint row `fG/(λλ'q)`. -/
def endSymbol : Event → Space × Space → ℂ :=
  rowSymbol fun p θ θ' => endRow P (fun r => f r θ) (fun r => g r θ') p θ θ'

variable {f g} {K₀ : Set Space} {Q : Set (Space × Space)} (hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hd : ∀ q ∈ side J.carrier Space, ∀ z ∈ Q, q ∈ domain P (unit z.1) (unit z.2))
    (hf : P.JointFunction f) (hg : P.JointFunction g)
    (h₀ : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
include hQ hd hf hg h₀

theorem endSymbol_pair : PairSymbol J K₀ Q (endSymbol P f g) :=
  rowSymbol_pair hQ hd (endRow_continuous P hf hg) fun p hp hp' θ θ' => by
    change f p θ * _ / _ = 0
    rw [h₀ p hp hp',zero_mul,zero_div]

/-- The multiplier `iafG/λ'` as a symbol of the Gram pairing. -/
theorem normalSymbol_pair : PairSymbol J K₀ Q (normalSymbol P f g) := by
  have ha : PairContinuous P fun p θ _ => Canonical.a P p θ :=
    ((PairField.left (P := P) PhaseSlab.joint_b).pair (P := P)).inv₀ fun w hw =>
      (P.b_pos hw.1.1 (mem_univ _)).ne'
  have hB : PairContinuous P fun p θ θ' =>
      Canonical.a P p θ * (f p θ * normalSlope P (fun r => g r θ') θ' p) :=
    ha.mul (((PairField.left hf).pair (P := P)).mul ((PairField.right (slope_joint P hg)).pair
      (P := P)))
  obtain ⟨c,m⟩ := angles_map (P := P) hQ hd
  have e (p : Event) (z : Space × Space) : normalSymbol P f g p z = Complex.I *
      ((Canonical.a P p (unit z.1) * (f p (unit z.1) *
        normalSlope P (fun r => g r (unit z.2)) (unit z.2) p) * ‖z.2‖⁻¹ : ℝ) : ℂ) := by
    simp only [normalSymbol,normalSlope]
    push_cast
    ring
  refine ⟨?_,fun p hp hp' z _ => ?_⟩
  · refine ((continuousOn_const (c := Complex.I)).mul (Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.comp hB c m).mul (radii_continuous (J := J) hQ).2))).congr fun w _ => ?_
    exact e w.1 w.2
  · rw [e,h₀ p hp hp']
    simp

theorem bulkSymbol_pair (hK : IsClosed K₀) (i : Fin 9) :
    PairSymbol J K₀ Q (bulkSymbol P f g i) := by
  refine rowSymbol_pair hQ hd (normalRow_continuous P hf hg i) fun p hp hp' θ θ' => ?_
  have h₁ : (diff J (fun r => f r θ) p : ℝ × Space →L[ℝ] ℝ) = 0 :=
    derivative_off hK (fun r hr hr' => h₀ r hr hr' θ) hp hp'
  have h₂ := h₀ p hp hp' θ
  have h₃ (X : ℝ × Space) : (diff J (fun r => f r θ) p) X = 0 :=
    (DFunLike.congr_fun h₁ X).trans rfl
  fin_cases i
  · change diff J (fun r => f r θ) p _ * _ / _ = (0:ℝ)
    rw [h₃,zero_mul,zero_div]
  · change diff J (fun r => f r θ) p _ * _ / _ = (0:ℝ)
    rw [h₃,zero_mul,zero_div]
  · change diff J (fun r => f r θ) p _ * _ = (0:ℝ)
    rw [h₃,zero_mul]
  · change f p θ * _ / _ = (0:ℝ)
    rw [h₂,zero_mul,zero_div]
  · change _ * (f p θ * _) / _ = (0:ℝ)
    rw [h₂,zero_mul,mul_zero,zero_div]
  · change _ * (f p θ * _) / _ = (0:ℝ)
    rw [h₂,zero_mul,mul_zero,zero_div]
  · change -(_ * (f p θ * _) / _) = (0:ℝ)
    rw [h₂,zero_mul,mul_zero,zero_div,neg_zero]
  · change _ * (f p θ * _) / _ = (0:ℝ)
    rw [h₂,zero_mul,mul_zero,zero_div]
  · change _ * (f p θ * _) = (0:ℝ)
    rw [h₂,zero_mul,mul_zero]

end Symbols

end Curvature.Aggregation.CompactNormal
