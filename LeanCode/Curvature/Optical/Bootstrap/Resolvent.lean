import Curvature.Optical.Bootstrap.Resolvent.Apply
import Curvature.Optical.Bootstrap.Resolvent.Summands
import Curvature.Optical.Bootstrap.Resolvent.Result
import Curvature.Optical.Massive.Correction

/-!
# Common gradient decomposition for the two real summands

Lemma `st:fd112-2:resolvent`. The two corrected inverse witnesses
are selected before the small face and either input. The mixed sum
always uses unweighted Lebesgue measure. The component and intrinsic
energy formulations below use the same fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.FaceTraces.Inputs (grad)
open Massive.Besov (Bulk)
open Sobolev (Gradient HasWeakDeriv)
open Heat (Profiles)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {D : Massive.Block W} (S : Summand r Z D)

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

open Massive (clifford₁ clifford₂)
open Massive.Graph (Models)

def Both (C : Cutoff) (K₀ c B : ℝ) : Prop :=
  ∀ {p : Profiles} {h η s : ℝ} (A : SmallFace C p K₀ h η s), h + η ≤ c →
    Decomposes A first B ∧ Decomposes A second B

theorem common (C : Cutoff) (hk : 1 ≤ K₀) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ threshold K₀ ∧ 1 ≤ B ∧ Both C K₀ c B := by
  have hk' : 1 ≤ massiveCost K₀ := one_le_two.trans (constants hk).2.2.2.2
  obtain ⟨c,b,k,l,hc,hle,_,_,hl,h₁,h₂⟩ := Massive.Correction.correction.{0,0} C hk'
  let a := cost K₀ first Massive.FaceTraces.first b l
  let d := cost K₀ second Massive.FaceTraces.second b l
  refine ⟨c,max a d,hc,hle,le_max_of_le_left (le_max_left _ _),?_⟩
  intro p h η s A hs
  obtain ⟨M,R,hR,hE⟩ := h₁ A.massive hs hle
  obtain ⟨N,U,hU,hV⟩ := h₂ A.massive hs hle
  exact ⟨apply_inverse A first Massive.FaceTraces.first Massive.clifford₁ (zero_le_one.trans hl)
      hR hE (le_max_left a d),
    apply_inverse A second Massive.FaceTraces.second Massive.clifford₂ (zero_le_one.trans hl)
      hU hV (le_max_right a d)⟩

def intrinsicCost (K₀ B : ℝ) := energyCost K₀ * B * energyCost K₀

/-- State the estimates also in the area graph energies of the face.
The component comparison is used only on the two input energies and
on the primitive. The mixed error stays in the chart throughout. -/
theorem intrinsic {B : ℝ} (hB : 1 ≤ B) (hr : r = 1 ∨ r = 2)
    (hD : Decomposes A S B) (e : (PlaneEvent → Z) → ℝ≥0∞)
    (he : ∀ z, energy s z ≤ ENNReal.ofReal (energyCost K₀) * e z) :
    ∃ T, Operator S C s B T ∧
      ∀ {F : PlaneEvent → ListSpace r} {z a b : PlaneEvent → Z},
        ContDiffOn ℝ ∞ F (Planar.strip s) → (∀ x ∈ Planar.strip s, F x ∈ S.valid) →
        A.setting.energy F < ⊤ → e z < ⊤ → mixed C s a < ⊤ →
        AEStronglyMeasurable a (slab s) → MemLp b 2 (slab s) →
        Hodge.WeakTime s z (fun x => S.contract (gradient A F x) - a x - b x) →
        ∃ H : Input A S F z a b, ∃ P G d, Output A S H T B P G d ∧
          gradientEnergy A P ≤ ENNReal.ofReal (intrinsicCost K₀ B) * e z ∧
          mixed C s G ≤ ENNReal.ofReal (intrinsicCost K₀ B) *
            (e z + A.setting.energy F + mixed C s a) := by
  obtain ⟨T,ht,hT⟩ := hD
  refine ⟨T,ht,?_⟩
  intro F z a b hF hv hf hz ha hm hb hw
  have heF := (tensor_comparison A hr F).1
  let H : Input A S F z a b :=
    ⟨hF,hv,heF.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),
      (he z).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz),ha,hm,hb,hw⟩
  obtain ⟨P,G,d,h⟩ := hT H
  have hc := energyCost_one K₀
  have hn := zero_le_one.trans hc
  have hc' := ENNReal.one_le_ofReal.mpr hc
  refine ⟨H,P,G,d,h,?_,?_⟩
  · rw [intrinsicCost,ENNReal.ofReal_mul (mul_nonneg hn (zero_le_one.trans hB)),
      ENNReal.ofReal_mul hn,mul_assoc,mul_assoc]
    exact (gradient_comparison A hr P).2.trans (mul_le_mul_right
      (h.energy_le.trans (mul_le_mul_right (he z) _)) _)
  have he' := add_le_add (add_le_add (he z) heF)
    (show mixed C s a ≤ ENNReal.ofReal (energyCost K₀) * mixed C s a from le_mul_of_one_le_left zero_le hc')
  rw [← mul_add,← mul_add] at he'
  rw [intrinsicCost,mul_assoc,ENNReal.ofReal_mul hn,ENNReal.ofReal_mul (zero_le_one.trans hB),
    mul_assoc,mul_assoc]
  exact (h.mixed_le.trans (mul_le_mul_right he' _)).trans (le_mul_of_one_le_left zero_le hc')

end Curvature.Optical.Bootstrap.Resolvent
