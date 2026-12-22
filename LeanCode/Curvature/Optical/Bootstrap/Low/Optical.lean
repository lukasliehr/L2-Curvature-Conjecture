import Curvature.Optical.Bootstrap.Low.Linear
import Curvature.Optical.Bootstrap.Low.Multiplier
import Curvature.Optical.Bootstrap.Low.Products
import Curvature.Optical.Massive.EnergySpace.Smooth

/-!
# Lapse energy and the two lapse product terms

The logarithmic section derivative is the difference of two energy
fields of the same type. Use the real Euclidean component estimate
on this difference, then use the lapse multiplier on its product.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace)
open Sharp.Euclidean (energy realSize)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive (Family Projection Ambient Admissible Xq)
open Massive.EnergyProduct (restrict spatialNorm)
open Massive.EnergySpace (smoothCost smoothCost_pos)
open Sobolev (L2Class Hs)
open Fourier.ProductL2 (slice)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {a b : ι → ℕ} {u w : κ → ℕ} {q : ℕ}

namespace Low

def flat (K₀ : ℝ) (q : ℕ) := smoothCost (traceCost K₀) (0+q) * faceCost K₀
def vCost (K₀ : ℝ) := 4 * flat K₀ 1
def vPair (K₀ : ℝ) (a b : ι → ℕ) :=
  Massive.EnergyProduct.flatCost (finrank ℝ (ListSpace (0+1))) (finrank ℝ (Ambient a b)) *
    vCost K₀ * Massive.EnergySpace.cost (massiveCost K₀) a b

theorem flat_pos (K₀ : ℝ) (q : ℕ) : 0 < flat K₀ q :=
  mul_pos (smoothCost_pos _ _) (zero_lt_one.trans_le (one_le_faceCost K₀))

theorem vCost_pos (K₀ : ℝ) : 0 < vCost K₀ := mul_pos (by norm_num) (flat_pos K₀ _)

end Low

namespace SmallFace

variable (A : SmallFace C p K₀ h η s)

theorem comparison_smooth {F : SlabField 0 q} (hf : Smooth s F) :
    energy s (A.setting.list F) ≤ ENNReal.ofReal (smoothCost (traceCost K₀) (0+q)) *
      A.setting.energy (A.setting.list F) ∧ A.setting.energy (A.setting.list F) ≤
      ENNReal.ofReal (smoothCost (traceCost K₀) (0+q)) * energy s (A.setting.list F) :=
  Massive.EnergySpace.smooth _ _ A.metric (fun _ _ => rfl) (fun _ _ => rfl) A.coordinates hf

theorem flat_size {F : SlabField 0 q} (hf : Smooth s F)
    (he : A.bound F ≤ ENNReal.ofReal (faceCost K₀*η)) :
    energy s (A.setting.list F) ≤ ENNReal.ofReal (Low.flat K₀ q * η) := by
  rw [Low.flat,mul_assoc,ENNReal.ofReal_mul (smoothCost_pos _ _).le]
  exact (A.comparison_smooth hf).1.trans (mul_le_mul_right
    (le_trans (le_trans le_self_add le_self_add) he) _)

theorem v_smooth : Smooth s A.v := by
  rw [A.v_eq]
  intro i j
  simp only [Pi.sub_apply,map_sub]
  exact (CutTrace.kappa_smooth A.setting i j).sub (A.setting.kappaBar_smooth i j)

theorem v_flat : energy s (A.setting.list A.v) ≤ ENNReal.ofReal (Low.vCost K₀ * η) := by
  have he : A.setting.list A.v =
      A.setting.list A.setting.kappa - A.setting.list A.setting.kappaBar := by
    funext z
    simp only [Hodge.Setting.list,A.v_eq,Pi.sub_apply,map_sub]
  have h₁ := A.flat_size (CutTrace.kappa_smooth A.setting) A.kappa
  have h₂ := A.flat_size A.setting.kappaBar_smooth A.kappaBar
  rw [he]
  refine (Low.energy_sub A.duration (h₁.trans_lt ENNReal.ofReal_lt_top)
    (h₂.trans_lt ENNReal.ofReal_lt_top)).trans
      ((mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq ?_)
  rw [Low.vCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  ring

theorem v_energy : A.setting.energy (A.setting.list A.v) ≤
    ENNReal.ofReal (smoothCost (traceCost K₀) (0+1) * Low.vCost K₀ * η) := by
  rw [mul_assoc,ENNReal.ofReal_mul (smoothCost_pos _ _).le]
  exact (A.comparison_smooth A.v_smooth).2.trans (mul_le_mul_right A.v_flat _)

variable {A} {R : A.family.Bundle a b} {f : PlaneEvent → Ambient a b}
    (d : Massive.EnergySpace.Data A.family R f)
    (B : ListSpace (0+1) →L[ℝ] Ambient a b →L[ℝ] Ambient u w)

theorem v_product :
    Xq C .two (restrict s (fun z => B (A.setting.list A.v z) (f z))) ≤
      ENNReal.ofReal (Low.vPair K₀ a b) * ENNReal.ofReal η * ‖B‖ₑ * d.size := by
  obtain ⟨v⟩ := (Massive.EnergySpace.components_iff A.duration).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (A.v_flat.trans_lt ENNReal.ofReal_lt_top))
  have hh := (Massive.EnergyProduct.components C B A.duration v d.components.mem.1
    d.components.spatial).2
  have hx : eLpNorm d.components.section₁ 2 (time s) ≤ d.components.size :=
    le_trans le_self_add le_self_add
  refine (le_add_self.trans hh).trans ((mul_le_mul' (mul_le_mul_right A.v_flat _)
    (hx.trans d.lower)).trans_eq ?_)
  have hp := Massive.EnergyProduct.flatCost_pos (finrank ℝ (ListSpace (0+1)))
    (finrank ℝ (Ambient a b))
  have hv := Low.vCost_pos K₀
  rw [Low.vPair,ENNReal.ofReal_mul hv.le,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hp.le]
  ring

theorem dn_product :
    Xq C .two (restrict s (fun z => B (A.setting.list (BroadFace.Chart.dP A.setting.n) z)
      (f z))) + Xq C .two (restrict s (fun z => B (A.setting.list A.v z) (f z))) ≤
      (ENNReal.ofReal Massive.Multiplier.cost * ENNReal.ofReal (coeffBound K₀) + 1) *
        ENNReal.ofReal (Low.vPair K₀ a b) * ENNReal.ofReal η * ‖B‖ₑ * d.size := by
  let G := restrict s (fun z => B (A.setting.list A.v z) (f z))
  have he : restrict s (fun z => B (A.setting.list (BroadFace.Chart.dP A.setting.n) z) (f z)) =
      (fun z => A.n z.1 z.2 • G z) := by
    funext z
    dsimp only [G,Massive.EnergyProduct.restrict,n,Hodge.Setting.list]
    rw [A.dP_eq (q := (z.1,z.2)) (ClosedData.mem z.1.property),map_smul,map_smul,smul_apply]
  rw [he]
  have h₁ := v_product d B
  exact (add_le_add ((A.lapse_product G).trans (mul_le_mul_right h₁ _)) h₁).trans_eq (by ring)

end SmallFace
end Curvature.Optical.Bootstrap
