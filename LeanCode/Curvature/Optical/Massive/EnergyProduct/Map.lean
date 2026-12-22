import Curvature.Optical.Massive.Arrays

/-!
# Bilinear multiplication into the quarter-order space

For `st:fm110-2:energy-product`, the multiplication map between
Sobolev classes is determined by the ordinary product of physical
representatives. The bound proves continuity before composition
with jointly measurable time data.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.EnergyProduct

open Sharp (X Cutoff)
open Sobolev (L2Class Hs)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (C : Cutoff) (b : V →L[ℝ] W →L[ℝ] E)

abbrev Half (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Hs.realSpace (1/2) 2 V
abbrev First (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Hs.realSpace 1 2 V
abbrev Quarter (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Hs.realSpace (1/4) 2 V

theorem h₂ : (0:ℝ) ≤ 1/2 := by norm_num
theorem h₄ : (0:ℝ) ≤ 1/4 := by norm_num

def factor (m n : ℕ) := Arrays.cost m n

theorem one_le_factor (m n : ℕ) : 1 ≤ factor m n := (Arrays.cost_bounds m n).1

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

include C in
theorem existence (u : Half V) (w : First W) :
    ∃ z : Quarter E,
      ‖z‖ ≤ factor (finrank ℝ V) (finrank ℝ W) * ‖b‖ * ‖u‖ * ‖w‖ ∧
      ⇑(Hs.realPhysical h₄ z) =ᵐ[volume]
        fun x => b (Hs.realPhysical h₂ u x) (Hs.realPhysical zero_le_one w x) := by
  have H := Arrays.products C b (a := 1/2) (by norm_num)
    (u := ⇑(Hs.realPhysical h₂ u)) (v := ⇑(Hs.realPhysical zero_le_one w))
    ⟨h₂,u,le_rfl,EventuallyEq.rfl⟩ ⟨zero_le_one,w,le_rfl,EventuallyEq.rfl⟩
  have hh : (1/2:ℝ)/2 = 1/4 := by norm_num
  rw [hh] at H
  obtain ⟨_,z,hz,he⟩ := H
  exact ⟨z,hz,he⟩

def value (u : Half V) (w : First W) := (existence C b u w).choose

theorem value_bound (u : Half V) (w : First W) :
    ‖value C b u w‖ ≤ factor (finrank ℝ V) (finrank ℝ W) * ‖b‖ * ‖u‖ * ‖w‖ :=
  (existence C b u w).choose_spec.1

theorem value_ae (u : Half V) (w : First W) :
    ⇑(Hs.realPhysical h₄ (value C b u w)) =ᵐ[volume]
      fun x => b (Hs.realPhysical h₂ u x) (Hs.realPhysical zero_le_one w x) :=
  (existence C b u w).choose_spec.2

def linear : Half V →ₗ[ℝ] First W →ₗ[ℝ] Quarter E where
  toFun u := {
    toFun := value C b u
    map_add' v w := by
      apply Hs.realPhysical_injective h₄
      rw [map_add]
      apply Lp.ext
      refine (value_ae C b _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      rw [map_add]
      filter_upwards [value_ae C b u v,value_ae C b u w,
        Lp.coeFn_add (Hs.realPhysical zero_le_one v) (Hs.realPhysical zero_le_one w)] with x hx hy hz
      simp only [hz,Pi.add_apply,hx,hy,map_add]
    map_smul' c w := by
      apply Hs.realPhysical_injective h₄
      rw [map_smul]
      apply Lp.ext
      refine (value_ae C b _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
      rw [map_smul]
      filter_upwards [value_ae C b u w,Lp.coeFn_smul c (Hs.realPhysical zero_le_one w)] with x hx hy
      simp only [hy,Pi.smul_apply,hx,map_smul,RingHom.id_apply] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change value C b (u+v) w = value C b u w + value C b v w
    apply Hs.realPhysical_injective h₄
    rw [map_add]
    apply Lp.ext
    refine (value_ae C b _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    rw [map_add]
    filter_upwards [value_ae C b u w,value_ae C b v w,
      Lp.coeFn_add (Hs.realPhysical h₂ u) (Hs.realPhysical h₂ v)] with x hx hy hz
    simp only [hz,Pi.add_apply,hx,hy,map_add,add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    change value C b (c • u) w = c • value C b u w
    apply Hs.realPhysical_injective h₄
    rw [map_smul]
    apply Lp.ext
    refine (value_ae C b _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    rw [map_smul]
    filter_upwards [value_ae C b u w,Lp.coeFn_smul c (Hs.realPhysical h₂ u)] with x hx hy
    simp only [hy,Pi.smul_apply,hx,map_smul,smul_apply]

def product : Half V →L[ℝ] First W →L[ℝ] Quarter E :=
  (linear C b).mkContinuous₂ _ (value_bound C b)

end Curvature.Optical.Massive.EnergyProduct
