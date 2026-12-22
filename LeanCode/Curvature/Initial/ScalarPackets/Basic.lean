import Curvature.Initial.ScalarAssembly

/-!
# Extended band constants

Definition `st:scalar-assembly:packet-def`. The least uniform constant
is formed before proving square integrability of the outputs.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign)
open Parabolic.Graph (Field)

def AngleSupport (f : D) (A : Set Sphere) : Prop :=
  ∀ᵐ ξ ∂volume, Differentiate.unit ξ ∉ A → f.val ξ = 0

def BallSupport (f : D) (R : ℝ) : Prop :=
  ∀ᵐ ξ ∂volume, R < ‖ξ‖ → f.val ξ = 0

def extended {E : Type*} [NormedAddCommGroup E] (F : Space → E) :=
  eLpNorm F 2 volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Linear in the first entry, in the convention of the scalar packet. -/
def pair (F G : Space → E) : ℂ := ∫ x, ⟪G x,F x⟫_ℂ

theorem pair_eq [CompleteSpace E] {F G : Space → E}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    pair F G = ⟪hG.toLp G,hF.toLp F⟫_ℂ := by
  rw [pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with x hf hg
  rw [hf,hg]

omit [InnerProductSpace ℂ E] in
theorem extended_eq {F : Space → E} (hF : MemLp F 2 volume) :
    extended F = ‖hF.toLp F‖ₑ := by
  rw [extended,Lp.enorm_toLp]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Space × Sphere → E} {hb : Bounded b} {Λ B : ℝ}

theorem mem_of_extended {f : D} {C : ℝ≥0∞}
    (hC : C < ⊤) (h : extended (a.T σ hb f) ≤ C * ‖f.val‖ₑ) :
    MemLp (a.T σ hb f) 2 volume :=
  ⟨(a.T_borel σ hb f).aestronglyMeasurable,
    h.trans_lt (ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr enorm_ne_top))⟩

def bandConstant (a : Phase g u R₀) (σ : Sign) (hb : Bounded b) (Λ B : ℝ) : ℝ≥0∞ :=
  ⨆ f : D, ⨆ (_ : f ∈ band Λ B), ⨆ (_ : f ≠ 0), extended (a.T σ hb f) / ‖f.val‖ₑ

theorem bandConstant_le {C : ℝ≥0∞}
    (h : ∀ f ∈ band Λ B, extended (a.T σ hb f) ≤ C * ‖f.val‖ₑ) :
    bandConstant a σ hb Λ B ≤ C := by
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hn => ?_
  have hz : f.val ≠ 0 := fun he => hn (Subtype.ext he)
  exact (ENNReal.div_le_iff (enorm_ne_zero.mpr hz) enorm_ne_top).mpr (h f hf)

theorem band_bound (a : Phase g u R₀) (σ : Sign) (hb : Bounded b)
    {f : D} (hf : f ∈ band Λ B) :
    extended (a.T σ hb f) ≤ bandConstant a σ hb Λ B * ‖f.val‖ₑ := by
  by_cases hn : f = 0
  · subst f
    simp [extended]
  have hz : f.val ≠ 0 := fun he => hn (Subtype.ext he)
  apply (ENNReal.div_le_iff (enorm_ne_zero.mpr hz) enorm_ne_top).mp
  exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hn le_rfl))

theorem bandConstant_finite {C : ℝ}
    (h : ∀ f ∈ band Λ B, extended (a.T σ hb f) ≤ ENNReal.ofReal C * ‖f.val‖ₑ) :
    bandConstant a σ hb Λ B < ⊤ :=
  (bandConstant_le h).trans_lt ENNReal.ofReal_lt_top

theorem band_mem (h : bandConstant a σ hb Λ B < ⊤) {f : D} (hf : f ∈ band Λ B) :
    MemLp (a.T σ hb f) 2 volume :=
  mem_of_extended h (band_bound a σ hb hf)

theorem bandConstant_zero (a : Phase g u R₀) (σ : Sign) (hb : Bounded b)
    (h : ∀ f ∈ band Λ B, f = 0) : bandConstant a σ hb Λ B = 0 := by
  apply le_antisymm _ bot_le
  apply bandConstant_le
  intro f hf
  simp [h f hf,extended]

end Curvature.Initial.ScalarAssembly
