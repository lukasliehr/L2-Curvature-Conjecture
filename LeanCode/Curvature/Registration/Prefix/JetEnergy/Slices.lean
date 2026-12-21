import Curvature.Registration.Prefix.Jets.Basic
import Curvature.Registration.Prefix.JetEnergy.Array
import Curvature.Registration.Prefix.GraphSobolev
import Curvature.SpatialCap.Cut

/-!
# Scalar jet norms on every closed cut

Part 19, `jet:energy`, Step 1. The graph input is finite for each
member. The estimate itself uses only its actual size. The section
bound is pointwise for all levels, without taking a measurable
supremum in time.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Angular (Sphere)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

namespace Family.Base

variable {A : SignedReference s cStar Cext M η} (I : Base W F A)

theorem input_le_Y (p : ℕ) : I.jetInput p ≤ I.Y p :=
  le_self_add.trans le_self_add

theorem energy_le_Y (q : ℕ) : I.energySize (I.cap.R.w q) ≤ I.Y (q+1) :=
  le_add_self.trans le_self_add

theorem face_le_Y (q : ℕ) : I.faceSize (I.cap.R.w q) ≤ I.Y (q+1) := le_add_self

structure ArrayBounds (C : I.Configuration) (q : ℕ) (t : ℝ) (B : ℝ≥0∞) : Prop where
  two : eLpNorm (fun x => I.jetArray q (t,x)) 2
    ((I.coord.μ t).restrict (C.setting.region.cut t)) ≤ B
  six : eLpNorm (fun x => I.jetArray q (t,x)) 6
    ((I.coord.μ t).restrict (C.setting.region.cut t)) ≤ B
  lorentz : Lorentz.two ((I.coord.μ t).restrict (C.setting.region.cut t))
    (fun x => I.jetArray q (t,x)) 6 ≤ B
  four : ∀ k : Fin 2 × Sphere × ℝ, eLpNorm (fun x => I.jetArray q (t,x)) 4
    (((C.setting.faces k).area t).restrict ((C.setting.faces k).cutSection C.setting.region t)) ≤ B

end Family.Base

namespace Prefix.Jets

def sliceFactor (F : FamilyConstants) (ME : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ME + ENNReal.ofReal (SpatialCap.cutConstant ((F.R₁+F.Rin)/2) F.Λ) *
    (ENNReal.ofReal ME + 3 + 1)

theorem sliceFactor_lt_top (F : FamilyConstants) (ME : ℝ) :
    sliceFactor F ME < ⊤ := by
  unfold sliceFactor
  finiteness

namespace Setting

variable {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME) (i : ι)

include h

theorem Y_finite (p : ℕ) : (P.I i).Y p < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨(P.I i).input_finite _ ((P.I i).cap.R.w_smooth (p-1)),
      (h.strip i (p-1)).derivatives⟩,(h.strip i (p-1)).faces⟩

theorem totalY_finite (p : ℕ) : (P.I i).totalY p < ⊤ :=
  ENNReal.sum_lt_top.mpr fun q _ => h.Y_finite i q

theorem array_bound (q : ℕ) (t : ℝ) (ht : t ∈ (P.I i).cut.J) :
    (P.I i).ArrayBounds (P.comparison i) q t (sliceFactor F ME * (P.I i).Y (q+1)) := by
  let I := P.I i
  let S := (P.comparison i).setting
  let z := I.jetArray q
  let y := I.Y (q+1)
  have hv : I.valueSize (I.cap.R.w q) ≤ ENNReal.ofReal ME * y :=
    (h.strip i q).value.trans (mul_le_mul_right le_self_add _)
  have hl : S.region.cutH1 t z + S.region.graphH1 z ≤ (ENNReal.ofReal ME + 3 + 1) * y := by
    rw [add_mul,add_mul,one_mul]
    exact add_le_add ((I.cutH1_le q (P.comparison i) t ht).trans
      (add_le_add hv (mul_le_mul_right (I.energy_le_Y q) _)))
      ((I.graphH1_le _ (I.cap.R.w_smooth q)).trans (I.input_le_Y (q+1)))
  have hb := (S.cut (half_pos (add_pos F.R₁_pos F.pos)) I.G.terminal_radius
    (I.array_smooth q) ht).trans (mul_le_mul_right hl _)
  have hb' : eLpNorm (fun x => z (t,x)) 6 ((I.coord.μ t).restrict (S.region.cut t)) +
      Lorentz.two ((I.coord.μ t).restrict (S.region.cut t)) (fun x => z (t,x)) 6 +
      (⨆ k, eLpNorm (fun x => z (t,x)) 4
        (((S.faces k).area t).restrict ((S.faces k).cutSection S.region t))) ≤
      sliceFactor F ME * y := by
    rw [sliceFactor,add_mul,mul_assoc]
    exact hb.trans le_add_self
  refine ⟨?_,(le_self_add.trans le_self_add).trans hb',
    (le_add_self.trans le_self_add).trans hb',fun k => (le_iSup _ k).trans (le_add_self.trans hb')⟩
  rw [I.comparison_slice,sliceFactor,add_mul]
  exact ((I.array_value_le q t ht).trans hv).trans le_self_add

end Setting
end Prefix.Jets
end Curvature.Registration
