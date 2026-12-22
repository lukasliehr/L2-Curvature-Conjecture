import Curvature.Optical.Bootstrap.Torsion.Estimates.Mass
import Curvature.Optical.Bootstrap.Torsion.Rows
import Curvature.Optical.Bootstrap.Resolvent.Optical
import Curvature.Optical.Bootstrap.Resolvent.Products

/-!
# First-block data for the torsion decomposition

Steps 2 and 3 of `st:fd112-2:torsion`. The two curvature products
and the lapse differential give quadratic contributions. The reflected
error uses just its bulk Fourier estimate. Testing the scalar-pair
identity identifies the mass term before any inverse is used.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X Cutoff slab)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open GraphPair (scalarDatum)
open Resolvent (mixed mixed_mem mixed_map mixed_add mixed_product mixed_lapse_bound mixed_dn
  productCost productCost_nonneg dnCost dnCost_nonneg lapseCost lapseCost_nonneg
  zeta_energy chi_energy incoming_energy first pairEnergy Input)

variable {C : Cutoff} {p : Profiles} {K₀ h η s Cₛ : ℝ} (A : SmallFace C p K₀ h η s)
    {W E : PlaneEvent → X}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

local notation "ζ" => A.setting.list A.setting.zeta

def quadraticCost (K₀ : ℝ) :=
  productCost forms (Resolvent.fieldCost K₀) (Resolvent.fieldCost K₀) +
    productCost square (Resolvent.fieldCost K₀) (Resolvent.fieldCost K₀)

theorem quadraticCost_nonneg (K₀ : ℝ) : 0 ≤ quadraticCost K₀ :=
  add_nonneg (productCost_nonneg _ _ _) (productCost_nonneg _ _ _)

theorem quadratic_bound :
    mixed C s (quadratic A) ≤ ENNReal.ofReal (quadraticCost K₀ * η^2) := by
  have h₁ := mixed_product A forms (chi_energy A) (incoming_energy A)
  have h₂ := mixed_product A square (zeta_energy A) (zeta_energy A)
  rw [quadraticCost,add_mul,ENNReal.ofReal_add
    (mul_nonneg (productCost_nonneg _ _ _) (sq_nonneg _))
    (mul_nonneg (productCost_nonneg _ _ _) (sq_nonneg _))]
  exact (mixed_add _ _ _ _).trans (add_le_add h₁ h₂)

def lowerCost (K₀ : ℝ) :=
  lapseCost K₀ * quadraticCost K₀ + dnCost K₀ covectors (Resolvent.fieldCost K₀)

theorem lowerCost_nonneg (K₀ : ℝ) : 0 ≤ lowerCost K₀ :=
  add_nonneg (mul_nonneg (lapseCost_nonneg _) (quadraticCost_nonneg _)) (dnCost_nonneg _ _ _)

theorem lower_bound :
    mixed C s (A.setting.n • quadratic A + lapse A) ≤ ENNReal.ofReal (lowerCost K₀ * η^2) := by
  have h₁ := mixed_lapse_bound A (quadratic_bound A)
  have h₂ := mixed_dn A covectors (zeta_energy A)
  rw [lowerCost,add_mul,mul_assoc (lapseCost _),ENNReal.ofReal_add
    (mul_nonneg (lapseCost_nonneg _) (mul_nonneg (quadraticCost_nonneg _) (sq_nonneg _)))
    (mul_nonneg (dnCost_nonneg _ _ _) (sq_nonneg _))]
  exact (mixed_add _ _ _ _).trans (add_le_add h₁ h₂)

def error (E : PlaneEvent → X) := reflect ∘ E + (A.setting.n • quadratic A + lapse A)

theorem error_bound (hs : 0 < Cₛ) (he : mixed C s E ≤ ENNReal.ofReal (Cₛ * η)) :
    mixed C s (error A E) ≤ ENNReal.ofReal ((Cₛ + lowerCost K₀) * η) := by
  have hη := A.positive
  have hc := lowerCost_nonneg K₀
  have hr := (mixed_map C s reflect E).trans
    ((mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr reflect_le)).trans he)
  have hh : η^2 ≤ η := by nlinarith only [hη,A.input.size.2]
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (mixed_add _ _ _ _).trans (add_le_add hr ((lower_bound A).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hc))))

theorem weak_equation (hw : Hodge.WeakTime s W (scalarDatum A - E)) :
    Hodge.WeakTime s (reflect ∘ W)
      (fun z => first.contract (Resolvent.gradient A ζ z) - error A E z - last A z) := by
  refine Sobolev.HasWeakDeriv.congr (hw.postcomp reflect) EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  filter_upwards [equation_ae A] with z hz
  rw [Resolvent.gradient,hz,error,last]
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply',Pi.sub_apply,map_sub]
  abel

theorem input (hs : 0 < Cₛ) (hw : Hodge.WeakTime s W (scalarDatum A - E))
    (hb : pairEnergy A W + mixed C s E ≤ ENNReal.ofReal (Cₛ*η)) :
    Input A first ζ (reflect ∘ W) (error A E) (last A) := by
  have hz := (potential A (le_self_add.trans hb)).trans_lt ENNReal.ofReal_lt_top
  have he := (error_bound A hs (le_add_self.trans hb)).trans_lt ENNReal.ofReal_lt_top
  have hm := mixed_mem he
  have heq := weak_equation A hw
  have hf := first.contract.comp_memLp' (Resolvent.zeta_gradient_mem A)
  exact ⟨Massive.Commutator.list_smooth A.setting A.setting.zeta_smooth,
    fun _ _ => Resolvent.first_valid _,(zeta_energy A).trans_lt ENNReal.ofReal_lt_top,
    hz,he,hm.1,last_mem A hz hf hm heq,heq⟩

end Curvature.Optical.Bootstrap.Torsion
