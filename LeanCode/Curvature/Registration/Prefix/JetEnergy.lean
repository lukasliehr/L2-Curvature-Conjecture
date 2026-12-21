import Curvature.Registration.Prefix.JetEnergy.Source

/-!
# Energy for every ambient curvature slot on a short window

Part 19, Lemma `jet:energy`. For p = q + 1, finiteness is
`Setting.Y_finite` and `Setting.totalY_finite`, and the pointwise
slice estimates including the two ends are `Setting.array_bound`
and `Setting.slice`. The source is the covariant wave operator in
the same observer frame. All constants are chosen before the window
and member. There is no order-dependent change to the small data.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.Prefix.Jets

open Extension.Classical (Choices Setup)

/-- Coefficient of Y in the scalar source bound, before the time factor. -/
def feedbackFactor (F : FamilyConstants) (M ME : ℝ) (j : ℕ) :=
  let d := ((4+j : ℕ) : ℝ)
  ENNReal.ofReal 2 * (2 * spatialFactor F M j) + ENNReal.ofReal (2*d) +
    ENNReal.ofReal d * (sliceFactor F ME * volumeFactor F (1/42)) +
    ENNReal.ofReal (4*d + 4*d^2) * sliceFactor F ME

def energyFactor (F : FamilyConstants) (M ME : ℝ) (j : ℕ) :=
  1 + ENNReal.ofReal ME * (1 + 2 + feedbackFactor F M ME j)

theorem one_le_energyFactor (F : FamilyConstants) (M ME : ℝ) (j : ℕ) :
    1 ≤ energyFactor F M ME j := le_self_add

theorem energyFactor_lt_top (F : FamilyConstants) (M ME : ℝ) (j : ℕ) :
    energyFactor F M ME j < ⊤ := by
  have hh := spatialFactor_lt_top F M j
  have hs := sliceFactor_lt_top F ME
  have hv := volumeFactor_lt_top F (by norm_num : (0:ℝ) ≤ 1/42)
  unfold energyFactor feedbackFactor
  finiteness

private theorem combine (b c a t z y : ℝ≥0∞) :
    a + b * (a + t * (2 * z + c*y)) ≤ (1+b*(1+2+c)) * (a+t*z+t*y) := by
  have ha : a ≤ a+t*z+t*y := le_self_add.trans le_self_add
  have hz : t*z ≤ a+t*z+t*y := le_add_self.trans le_self_add
  have hy : t*y ≤ a+t*z+t*y := le_add_self
  rw [add_mul,one_mul,mul_assoc b]
  refine add_le_add ha (mul_le_mul_right ?_ _)
  rw [mul_add,mul_left_comm t 2 _,mul_left_comm t c _,← add_assoc,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add ha (mul_le_mul_right hz _)) (mul_le_mul_right hy _)

namespace Setting

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME) (i : ι) {q : ℕ}

include h

theorem source_bound (hq : q+1 ≤ j) :
    (P.I i).sourceNorm ((P.I i).cap.R.w q) ≤ ENNReal.ofReal (√(F.ℓ W.d)) *
      (2 * (P.I i).boxNorm q + feedbackFactor F M ME j * (P.I i).Y (q+1)) := by
  let I := P.I i
  let R := I.cap.R
  let d := ((4+j : ℕ) : ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have hb : sliceFactor F ME * I.Y (q+1) < ⊤ :=
    ENNReal.mul_lt_top (sliceFactor_lt_top _ _) (h.Y_finite i _)
  have h₀ := Family.Base.Mixed.bulk (I := I) (R.jetBox_continuous q)
    (le_refl (I.boxNorm q))
  have h₁ := (h.spatial i hq).scale (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := (I.time_product q (h.Y_finite i _)).scale (by positivity : 0 ≤ 2*d)
  have h₃ := (I.differentiated_product q hb (fun _ ht => h.jet_six i q ht)).scale hd
  have h₄ := (I.quadratic_product (P.comparison i) q (fun _ ht => h.jet_six i q ht)).scale
    (by positivity : 0 ≤ 4*d + 4*d^2)
  have he := ((((h₀.add h₁).add h₂).add h₃).add h₄).to_source (R.w q)
    (fun p => R.scalar_source_le q p hq)
  refine he.trans_eq ?_
  unfold feedbackFactor
  dsimp only [d,I]
  ring

theorem energy_bound (hq : q+1 ≤ j) :
    (P.I i).Y (q+1) ≤ energyFactor F M ME j *
      ((P.I i).jetInput (q+1) + ENNReal.ofReal (√(F.ℓ W.d)) * (P.I i).boxNorm q +
        ENNReal.ofReal (√(F.ℓ W.d)) * (P.I i).Y (q+1)) := by
  let I := P.I i
  conv_lhs => rw [Family.Base.Y,add_assoc]
  unfold energyFactor
  refine le_trans ?_ (combine (ENNReal.ofReal ME) (feedbackFactor F M ME j)
    (I.jetInput (q+1)) (ENNReal.ofReal (√(F.ℓ W.d))) (I.boxNorm q) (I.Y (q+1)))
  exact add_le_add le_rfl ((h.strip i q).energy.trans
    (mul_le_mul_right (add_le_add le_rfl (h.source_bound i hq)) _))

end Setting
end Curvature.Registration.Prefix.Jets
