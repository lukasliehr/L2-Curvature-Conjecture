import Curvature.Registration.Prefix.JetFlux.Zero
import Curvature.Registration.Prefix.JetFlux.Bounds

/-!
# Flux in the first curvature slot

Part 19, Lemma 130.14 (`jet:flux`). The zero-order flux is the
unweighted full flux of a member, with its family bound given by
`Setting.first_flux`. The higher-order estimate uses only items
1–3 of the jet setting. The constant is uniform through the chosen
rank and uses the original numerical parameters of the family.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Jets
open JetFlux

def jetFluxFactor (F : FamilyConstants) (ME : ℝ) (j : ℕ) :=
  1 + ∑ q ∈ Finset.range j, ENNReal.ofReal (pointFactor q) *
    (lapseFactor + coefficientFactor F * sliceFactor F ME + sliceFactor F ME ^ 2)

theorem jetFluxFactor_pos (F : FamilyConstants) (ME : ℝ) (j : ℕ) :
    0 < jetFluxFactor F ME j :=
  zero_lt_one.trans_le le_self_add

theorem jetFluxFactor_lt_top (F : FamilyConstants) (ME : ℝ) (j : ℕ) :
    jetFluxFactor F ME j < ⊤ := by
  have hh := coefficient_finite F
  have hs := sliceFactor_lt_top F ME
  have hl : lapseFactor < ⊤ := by unfold lapseFactor; finiteness
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.sum_lt_top.mpr (fun _ _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness))⟩

private theorem combine (F : FamilyConstants) (ME : ℝ) {j q : ℕ} (hq : q < j)
    (X Y : ℝ≥0∞) :
    ENNReal.ofReal (pointFactor q) *
      (lapseFactor * X + (coefficientFactor F * sliceFactor F ME) * X +
        sliceFactor F ME ^ 2 * Y) ≤ jetFluxFactor F ME j * (X + Y) := by
  let c := lapseFactor + coefficientFactor F * sliceFactor F ME
  let d := sliceFactor F ME ^ 2
  have hc : ENNReal.ofReal (pointFactor q) * (c+d) ≤ jetFluxFactor F ME j :=
    (Finset.single_le_sum (f := fun i => ENNReal.ofReal (pointFactor i) * (c+d))
      (fun _ _ => zero_le) (Finset.mem_range.mpr hq)).trans le_add_self
  refine le_trans ?_ (mul_le_mul_left hc (X+Y))
  rw [← add_mul,mul_assoc (ENNReal.ofReal (pointFactor q)) (c+d) _,add_mul c d]
  exact mul_le_mul_right (add_le_add (mul_le_mul_right le_self_add c)
    (mul_le_mul_right le_add_self d)) _

namespace Setting
open Extension.Classical (Choices Setup)
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*} {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME)

include h

theorem jet_flux (i : ι) {p : ℕ} (hp : 1 ≤ p) (hj : p ≤ j) :
    let I := P.I i
    I.Gq p ≤ jetFluxFactor F ME j *
      (I.Y p + ∑ d ∈ Finset.range (p-1), I.Y (d+1) * I.Y (p-1-d)) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  intro I
  exact iSup_le fun k => iSup_le fun θ => iSup_le fun v =>
    (h.slot_bound i k θ v q).trans (combine F ME hj _ _)

theorem Gq_finite (i : ι) {p : ℕ} (hj : p ≤ j) : (P.I i).Gq p < ⊤ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact h.zero_finite i
  · exact (h.jet_flux i hp hj).trans_lt (ENNReal.mul_lt_top (jetFluxFactor_lt_top _ _ _)
      (ENNReal.add_lt_top.mpr ⟨h.Y_finite i _,ENNReal.sum_lt_top.mpr fun _ _ =>
        ENNReal.mul_lt_top (h.Y_finite i _) (h.Y_finite i _)⟩))

end Setting
end Curvature.Registration.Prefix.Jets
