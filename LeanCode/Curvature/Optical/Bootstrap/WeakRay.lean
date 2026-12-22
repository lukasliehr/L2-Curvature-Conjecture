import Curvature.Optical.Bootstrap.WeakRay.Plane
import Curvature.Optical.Bootstrap.WeakRay.Columns
import Curvature.Optical.Bootstrap.WeakRay.Cutoff
import Curvature.Optical.Bootstrap.Resolvent.Comparison

/-!
# Weighted ray estimate for the broad fields

Lemma `st:fd112-2:weak-ray`. Translate a single bump to the ray of
interest. Only the field in the terminal integral is localized.
This leaves the original distributional time derivative intact.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff slab time Q kernelConstant)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Resolvent (mixed gradient)
open Sobolev (Gradient axis L2Class)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {F : PlaneEvent → ListSpace r}
    {P G : PlaneEvent → Gradient 2 (ListSpace r)} {θ : X → ℝ} {a : Fin 2}

local notation "Iᵣ" => ListSpace r
local notation "Gᵣ" => Gradient 2 (ListSpace r)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def factor (K₀ K : ℝ) (r : ℕ) :=
  ENNReal.ofReal (columnCost K₀ r) * (ENNReal.ofReal K * ENNReal.ofReal K + 1)

def sumCost (K₀ K : ℝ) (r : ℕ) :=
  expense r (dnFactor K₀ r) (edgeFactor K₀ K) (ENNReal.ofReal K + 1) (factor K₀ K r)

def total (K₀ K : ℝ) (r : ℕ) :=
  1 + 2 * ENNReal.ofReal (kernelConstant 1) * (1 + 4 * sumCost K₀ K r)

theorem local_estimate {K : ℝ} (hθ : Localizer K θ s r)
    (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hf : energy s F < ⊤) (hp : energy s P < ⊤) (hg : mixed C s G < ⊤)
    (hw : Hodge.WeakTime s P (Resolvent.gradient A F - G)) :
    Q s (weighted θ F) ≤ total K₀ K r * dataSize C s F P G := by
  obtain ⟨hq,hl,hm,hu⟩ := terminal_bounds A hθ.smooth hθ.compact hθ.range hF hf
  let b := dataSize C s F P G
  let q := Q s (weighted θ F)
  have he : energy s F ≤ b := le_trans le_self_add le_self_add
  have hq' : q < ⊤ := hq
  have hb : b < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hf,hp⟩,hg⟩
  have h₁ := (hθ.bound hf).1
  have h₂ := (hθ.bound (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))).1
  have h₃ : energy s (weighted θ (weighted θ F)) + Q s (weighted θ (weighted θ F)) ≤
      (ENNReal.ofReal K * ENNReal.ofReal K + 1) * (b + q) := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (h₂.trans (mul_le_mul_right (h₁.trans
      (mul_le_mul_right (he.trans le_self_add) _)) _)) ((weighted_Q hθ.range).trans le_add_self)
  have hd := ENNReal.add_lt_top.mp (h₃.trans_lt
    (ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.mpr ⟨hb,hq'⟩)))
  have ht (a : Fin 2) : TerminalBound C s (integrand A θ F a)
      (sumCost K₀ K r * (b + q) * b) := by
    have hc := column_estimate A (weighted_smooth hθ.smooth (weighted_smooth hθ.smooth hF))
      hd.1 hd.2 a
    have hs := hc.trans (mul_le_mul_right h₃ _)
    rw [← mul_assoc] at hs
    exact integrand_bound A hθ hF hf hp hg hw a
      (hs.trans_lt (ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.mpr ⟨hb,hq'⟩))) hs
  choose v hv hv' _ using ht
  have heq (i : Fin 2) : ⇑(v i) =ᵐ[volume] fun x => fderiv ℝ (terminal A θ F) x (axis i) :=
    (hv i).trans (.of_forall fun x => (terminal_fderiv A hθ.smooth hF x i).symm)
  have hs := terminal_sup C ((terminal_smooth A hθ.smooth hF).of_le (by simp)) hm heq hv'
  apply absorb hq'
  rw [mul_assoc (2:ℝ≥0∞)]
  exact hl.trans (mul_le_mul_right (hs.trans (mul_le_mul_right (add_le_add
    (hu.trans (mul_le_mul_right he _)) le_rfl) _)) _)

def cutoffBound := uniform_cutoff.{0}.choose

def cost (K₀ : ℝ) (r : ℕ) := (total K₀ cutoffBound r).toReal

theorem total_finite (K₀ K : ℝ) (r : ℕ) : total K₀ K r ≠ ⊤ := by
  unfold total sumCost expense dnFactor edgeFactor factor
  finiteness

theorem cost_one (K₀ : ℝ) (r : ℕ) : 1 ≤ cost K₀ r := by
  rw [cost,← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (total_finite K₀ _ r) le_self_add

theorem every_ray (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hf : energy s F < ⊤) (hp : energy s P < ⊤) (hg : mixed C s G < ⊤)
    (hw : Hodge.WeakTime s P (Resolvent.gradient A F - G)) (x : X) :
    eLpNorm (fun t => F (t,x)) 2 (time s) ≤ ENNReal.ofReal (cost K₀ r) * dataSize C s F P G := by
  obtain ⟨θ,hθ,hk,hx,hr,he⟩ := uniform_cutoff.{0}.choose_spec.2 x
  have hm : Localizer cutoffBound θ s r := ⟨hθ,hk,hr,fun {_} h => he C h⟩
  have hl := local_estimate A hm hF hf hp hg hw
  rw [Q_literal A.duration (weighted_smooth hθ hF)] at hl
  rw [cost,ENNReal.ofReal_toReal (total_finite _ _ _)]
  simpa only [weighted,hx,one_smul] using (iSup_le_iff.mp hl x)

theorem weak_ray (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hf : energy s F < ⊤) (hp : energy s P < ⊤) (hg : mixed C s G < ⊤)
    (hw : Hodge.WeakTime s P (Resolvent.gradient A F - G)) :
    Q s F ≤ ENNReal.ofReal (cost K₀ r) * (energy s F + energy s P + mixed C s G) :=
  (Q_literal A.duration hF).trans_le (iSup_le (every_ray A hF hf hp hg hw))

open Massive.EnergySpace (Leaves weak_energy smoothCost smoothCost_pos)
open Resolvent (gradientEnergy gradientWords energy_isometry)

def comparison (K₀ : ℝ) (r : ℕ) :=
  max 1 (max (smoothCost (4*massiveCost K₀) r) (smoothCost (4*massiveCost K₀) (r+1)))

theorem intrinsic (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hf : A.setting.energy F < ⊤) (hp : gradientEnergy A P < ⊤)
    (hg : mixed C s G < ⊤) (hw : Hodge.WeakTime s P (Resolvent.gradient A F - G)) :
    Q s F ≤ ENNReal.ofReal (cost K₀ r * comparison K₀ r) *
      (A.setting.energy F + gradientEnergy A P + mixed C s G) ∧
    ∀ x, eLpNorm (fun t => F (t,x)) 2 (time s) ≤ Q s F := by
  have he := (weak_energy (Leaves.ofFace A.massive) A.small F).1
  have hd := (weak_energy (Leaves.ofFace A.massive) A.small (gradientWords r ∘ P)).1
  rw [energy_isometry] at hd
  have h₁ : energy s F ≤ ENNReal.ofReal (comparison K₀ r) * A.setting.energy F :=
    he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_left _ _))) _)
  have h₂ : energy s P ≤ ENNReal.ofReal (comparison K₀ r) * gradientEnergy A P :=
    hd.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_right _ _))) _)
  have h₃ : mixed C s G ≤ ENNReal.ofReal (comparison K₀ r) * mixed C s G :=
    le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (le_max_left _ _))
  constructor
  · rw [ENNReal.ofReal_mul (zero_le_one.trans (cost_one _ _)),mul_assoc,mul_add (ENNReal.ofReal (comparison K₀ r)),
      mul_add (ENNReal.ofReal (comparison K₀ r))]
    exact (weak_ray A hF (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))
      (h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp)) hg hw).trans
      (mul_le_mul_right (add_le_add (add_le_add h₁ h₂) h₃) _)
  rw [Q_literal A.duration hF]
  exact fun x => le_iSup_of_le x le_rfl

end Curvature.Optical.Bootstrap.WeakRay
