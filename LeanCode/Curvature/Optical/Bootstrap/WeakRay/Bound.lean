import Curvature.Optical.Bootstrap.WeakRay.Geometry.Lists
import Curvature.Optical.Bootstrap.Resolvent.Products
import Curvature.Optical.Estimates.RayRepresentatives

/-!
# Localizing the field in the weighted ray estimate

For `st:fd112-2:weak-ray` use a translated bump in the terminal
integral. Keep both weak inputs on the whole plane. One covariance
term contains the lapse differential, and one contains a derivative
of the bump. Neither requires differentiating a weak input.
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

open Resolvent (mixed_lapse mixed_energy lapseCost mixed_product_le)
open Massive.EnergyProduct (flatCost)
open RayRepresentatives (continuous_rayL2 rayL2_sup rayL2_eLpNorm rayL2)

def weighted (θ : X → ℝ) (F : PlaneEvent → Iᵣ) (z : PlaneEvent) := θ z.2 • F z

def edge (θ : X → ℝ) (F : PlaneEvent → Iᵣ) (a : Fin 2) (z : PlaneEvent) :=
  fderiv ℝ θ z.2 (axis a) • F z

def dataSize (C : Cutoff) (s : ℝ) (F : PlaneEvent → Iᵣ) (P G : PlaneEvent → Gᵣ) :=
  energy s F + energy s P + mixed C s G

structure Localizer (K : ℝ) (θ : X → ℝ) (s : ℝ) (r : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  range : ∀ x, θ x ∈ Icc 0 1
  bound : ∀ {F : PlaneEvent → ListSpace r}, energy s F < ⊤ →
    energy s (weighted θ F) ≤ ENNReal.ofReal K * energy s F ∧
    ∀ a, energy s (edge θ F a) ≤ ENNReal.ofReal K * energy s F

theorem weighted_smooth (hθ : ContDiff ℝ ∞ θ) (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) :
    ContDiffOn ℝ ∞ (weighted θ F) (Planar.strip s) :=
  (hθ.comp_contDiffOn contDiffOn_snd).smul hF

theorem weighted_Q (hθ : ∀ x, θ x ∈ Icc 0 1) :
    Q s (weighted θ F) ≤ Q s F := by
  unfold Q Sharp.xt
  apply eLpNorm_mono_enorm
  intro x
  rw [enorm_eq_self,enorm_eq_self]
  apply eLpNorm_mono
  intro t
  rw [weighted,norm_smul,Real.norm_of_nonneg (hθ x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ x).2

theorem Q_literal (hs : 0 < s) (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) :
    Q s F = ⨆ x, eLpNorm (fun t => F (t,x)) 2 (time s) := by
  let g := fun z => ‖F z‖
  have hc : ContinuousOn g (Icc 0 s ×ˢ univ) := hF.continuousOn.norm
  have he (y : X) : eLpNorm (fun t => F (t,y)) 2 (time s) = ‖rayL2 s g y‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (show 0 ≤ rayL2 s g y from Real.sqrt_nonneg _),
      rayL2_eLpNorm hc]
    exact (eLpNorm_norm _).symm
  refine Eq.trans ?_ ((rayL2_sup hs.le hc).symm.trans ?_)
  · unfold Q Sharp.xt
    apply eLpNorm_congr_enorm_ae
    exact .of_forall fun x => (enorm_eq_self _).trans (he x)
  exact iSup_congr fun y => eLpNorm_norm _

def dnFactor (K₀ : ℝ) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (lapseCost K₀) *
    (ENNReal.ofReal (flatCost (Module.finrank ℝ (ListSpace 1)) (Module.finrank ℝ (ListSpace r))) *
      ‖tensor r‖ₑ * ENNReal.ofReal (Low.vCost K₀))

theorem dn_mixed (hf : energy s F < ⊤) :
    mixed C s (dnTensor A F) ≤ dnFactor K₀ r * energy s F := by
  let v := A.setting.list A.v
  have he : dnTensor A F =ᵐ[slab s] A.setting.n • (fun z => tensor r (v z) (F z)) := by
    filter_upwards [RaySup.mem_strip s] with z hz
    simp only [dnTensor,v,Hodge.Setting.list,A.dP_eq hz,map_smul,smul_apply]
    rfl
  have hv : energy s v ≤ ENNReal.ofReal (Low.vCost K₀) :=
    A.v_flat.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (Low.vCost_pos K₀).le A.input.size.2))
  have hb := mixed_product_le (tensor r) C A.duration (hv.trans_lt ENNReal.ofReal_lt_top) hf
  rw [Resolvent.mixed_congr C he,dnFactor,mul_assoc]
  exact (mixed_lapse A _).trans
    (mul_le_mul_right (hb.trans (mul_le_mul_left (mul_le_mul_right hv _) _)) _)

def edgeFactor (K₀ K : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lapseCost K₀) * (ENNReal.ofReal (Massive.Arrays.bulkCost 1) * ENNReal.ofReal K)

theorem edge_mixed {K : ℝ} (hθ : Localizer K θ s r) (hf : energy s F < ⊤) (i : Fin 2) :
    mixed C s (A.setting.n • edge θ F i) ≤ edgeFactor K₀ K * energy s F := by
  have he := (hθ.bound hf).2 i
  have hb := mixed_energy C A.duration (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))
  rw [edgeFactor,mul_assoc,mul_assoc]
  exact (mixed_lapse A _).trans (mul_le_mul_right (hb.trans (mul_le_mul_right he _)) _)

/-- The quadratic estimate uses no division when the data or ray vanish. -/
theorem absorb {q b k m : ℝ≥0∞} (hq : q < ⊤)
    (h : q^2 ≤ 2 * k * (q * b + 2 * (m * (b + q) * b))) :
    q ≤ (1 + 2 * k * (1 + 4 * m)) * b := by
  rcases le_or_gt q b with hqb|hbq
  · exact hqb.trans (le_mul_of_one_le_left zero_le le_self_add)
  apply (ENNReal.mul_le_mul_iff_right (zero_le.trans_lt hbq).ne' hq.ne).mp
  have hh : b + q ≤ q + q := add_le_add hbq.le le_rfl
  calc
    q * q = q^2 := (sq _).symm
    _ ≤ 2 * k * (q * b + 2 * (m * (q + q) * b)) :=
      h.trans (by gcongr)
    _ = q * (2 * k * (1 + 4 * m) * b) := by ring
    _ ≤ q * ((1 + 2 * k * (1 + 4 * m)) * b) := mul_le_mul_right (mul_le_mul_left le_add_self b) q

end Curvature.Optical.Bootstrap.WeakRay
