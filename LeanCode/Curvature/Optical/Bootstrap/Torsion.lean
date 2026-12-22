import Curvature.Optical.Bootstrap.Torsion.Estimates
import Curvature.Optical.Bootstrap.Resolvent.Lapse

/-!
# Torsion decomposition with a mass remainder

Lemma `st:fd112-2:torsion`. Precompose the real first-block
operator with insertion of half the lapse-weighted mass into
the first scalar slot. The same operator has both bulk bounds,
and the mixed estimate for the known error is independent of
the size of the mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Torsion

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open GraphPair (scalarDatum)
open Resolvent (Slab Bounded mixed first pairEnergy energyCost lapseCost Decomposes HasResult)
open Sobolev (Gradient)

variable {C : Cutoff} {p : Profiles} {K₀ h η s R Cₛ : ℝ} (A : SmallFace C p K₀ h η s)
    {W E : PlaneEvent → X}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def halfSlot : ℝ →L[ℝ] X := (1/2 : ℝ) • massSlot

def insertMass : Slab s ℝ →L[ℝ] Slab s X :=
  (halfSlot.compLpL 2 _).comp (Resolvent.lapse A ℝ)

theorem insertMass_bound :
    Bounded C s (‖halfSlot‖ * max 1 (lapseCost K₀)) (insertMass A) :=
  (Bounded.map C s halfSlot).comp (Resolvent.lapse_bounded A ℝ)

theorem insertMass_eq (hm : MemLp A.mass 2 (slab s)) (hb : MemLp (last A) 2 (slab s)) :
    insertMass A (hm.toLp _) = hb.toLp _ := by
  apply Lp.ext
  refine (halfSlot.coeFn_compLpL (Resolvent.lapse A ℝ (hm.toLp _))).trans
    (EventuallyEq.trans ?_ hb.coeFn_toLp.symm)
  filter_upwards [Resolvent.lapse_ae A (hm.toLp _),hm.coeFn_toLp] with z hz he
  rw [hz,he,halfSlot,smul_apply,← map_smul,last,smul_eq_mul,smul_eq_mul]
  exact congrArg massSlot (by ring)

def dataCost (K₀ Cₛ : ℝ) :=
  energyCost K₀ * Cₛ +
    (energyCost K₀ * Cₛ + Resolvent.fieldCost K₀ + (Cₛ + lowerCost K₀))

def cost (K₀ R Cₛ : ℝ) :=
  max 1 (max (R * (‖halfSlot‖ * max 1 (lapseCost K₀))) (R * dataCost K₀ Cₛ))

theorem cost_one (K₀ R Cₛ : ℝ) : 1 ≤ cost K₀ R Cₛ := le_max_left _ _

private theorem estimate (hr : 0 ≤ R) (hs : 0 < Cₛ) (hη : 0 < η)
    {z f a x y : ℝ≥0∞}
    (hz : z ≤ ENNReal.ofReal (energyCost K₀ * Cₛ * η))
    (hf : f ≤ ENNReal.ofReal (Resolvent.fieldCost K₀ * η))
    (ha : a ≤ ENNReal.ofReal ((Cₛ + lowerCost K₀) * η))
    (hx : x ≤ ENNReal.ofReal R * z) (hy : y ≤ ENNReal.ofReal R * (z + f + a)) :
    x + y ≤ ENNReal.ofReal (cost K₀ R Cₛ * η) := by
  have hb : z + (z + f + a) ≤ ENNReal.ofReal (dataCost K₀ Cₛ * η) := by
    have hc := zero_le_one.trans (Resolvent.energyCost_one K₀)
    have hd := Resolvent.fieldCost_pos K₀
    have hl := lowerCost_nonneg K₀
    refine (add_le_add hz (add_le_add (add_le_add hz hf) ha)).trans_eq ?_
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by unfold dataCost; ring)
  refine (add_le_add hx hy).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_right hb _).trans ?_
  rw [← ENNReal.ofReal_mul hr,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_right _ _)) hη.le)

theorem torsion (hr : Decomposes A first R) (hs : 0 < Cₛ)
    (hw : Hodge.WeakTime s W (scalarDatum A - E))
    (hb : pairEnergy A W + mixed C s E ≤ ENNReal.ofReal (Cₛ*η)) :
    HasResult A (A.setting.list A.setting.zeta) A.mass (cost K₀ R Cₛ) := by
  obtain ⟨T,hT,h⟩ := hr
  have d := input A hs hw hb
  obtain ⟨P,G,v,ho⟩ := h d
  have hm := mass_mem A d.last
  refine ⟨P,G,v,T.comp (insertMass A),ho.primitive,ho.error,ho.weak,ho.mem,hm,?_,?_,?_⟩
  · rw [ContinuousLinearMap.comp_apply,insertMass_eq A hm d.last]
    exact ho.equation
  · exact (hT.bounded.comp (insertMass_bound A)).mono (le_max_of_le_right (le_max_left _ _))
  exact estimate ((norm_nonneg T).trans hT.bound) hs A.positive
    (potential A (le_self_add.trans hb)) (Resolvent.zeta_energy A)
    (error_bound A hs (le_add_self.trans hb)) ho.energy_le ho.mixed_le

end Curvature.Optical.Bootstrap.Torsion
