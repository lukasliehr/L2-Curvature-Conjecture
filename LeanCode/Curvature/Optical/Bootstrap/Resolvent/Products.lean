import Curvature.Optical.Bootstrap.Resolvent.Products.Lapse

/-!
# Quadratic errors in the torsion and shear decompositions

In `st:fd112-2:torsion` and `st:fd112-2:shear` the component
product estimate applies to full real lists. First control the
mixed norm by the two actual energies. For the differentiated
lapse use the energy of the logarithmic derivative, and put the
undifferentiated lapse outside the bilinear map.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab time)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy energy_finite_iff)
open Heat (Profiles)
open Massive.EnergyProduct (components flatCost flatCost_pos)
open Massive.EnergySpace (components_iff)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B L : ℝ} (A : SmallFace C p K₀ h η s)
    {V Y E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

section Product

variable (D : V →L[ℝ] Y →L[ℝ] E) {f : PlaneEvent → V} {g : PlaneEvent → Y}

def productCost (B L : ℝ) :=
  flatCost (finrank ℝ V) (finrank ℝ Y) * ‖D‖ * |B| * |L|

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
theorem productCost_nonneg (B L : ℝ) : 0 ≤ productCost D B L := by
  have hc := flatCost_pos (finrank ℝ V) (finrank ℝ Y)
  unfold productCost
  positivity

theorem mixed_product_le (C : Cutoff) (hs : 0 < s) (hf : energy s f < ⊤)
    (hg : energy s g < ⊤) :
    mixed C s (fun z => D (f z) (g z)) ≤
      ENNReal.ofReal (flatCost (finrank ℝ V) (finrank ℝ Y)) * ‖D‖ₑ * energy s f * energy s g := by
  obtain ⟨d⟩ := (components_iff hs).mp ((energy_finite_iff _).mp hf)
  obtain ⟨k⟩ := (components_iff hs).mp ((energy_finite_iff _).mp hg)
  have he := (components C D hs d k.mem.1 k.spatial).2
  have hv : eLpNorm k.section₁ 2 (time s) ≤ energy s g :=
    (le_trans le_self_add le_self_add).trans (k.energy_bounds hs).1
  exact (le_add_self.trans he).trans (mul_le_mul_right hv _)

include A in
theorem mixed_product (hf : energy s f ≤ ENNReal.ofReal (B*η))
    (hg : energy s g ≤ ENNReal.ofReal (L*η)) :
    mixed C s (fun z => D (f z) (g z)) ≤ ENNReal.ofReal (productCost D B L * η^2) := by
  have he := mixed_product_le D C A.duration (hf.trans_lt ENNReal.ofReal_lt_top)
    (hg.trans_lt ENNReal.ofReal_lt_top)
  have hη := A.positive
  have ha (b : ℝ) : ENNReal.ofReal (b*η) ≤ ENNReal.ofReal (|b| * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self b) hη.le)
  refine he.trans ((mul_le_mul' (mul_le_mul_right (hf.trans (ha B)) _)
    (hg.trans (ha L))).trans_eq ?_)
  have hc := flatCost_pos (finrank ℝ V) (finrank ℝ Y)
  rw [← ofReal_norm,← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),productCost]
  congr 1
  ring

theorem mixed_lapse_product (hf : energy s f ≤ ENNReal.ofReal (B*η))
    (hg : energy s g ≤ ENNReal.ofReal (L*η)) :
    mixed C s (A.setting.n • (fun z => D (f z) (g z))) ≤
      ENNReal.ofReal (lapseCost K₀ * productCost D B L * η^2) := by
  rw [mul_assoc]
  exact mixed_lapse_bound A (mixed_product A D hf hg)

end Product

section Differential

def dnCost (K₀ : ℝ) (D : ListSpace 1 →L[ℝ] V →L[ℝ] E) (B : ℝ) :=
  lapseCost K₀ * productCost D (Low.vCost K₀) B

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem dnCost_nonneg (K₀ : ℝ) (D : ListSpace 1 →L[ℝ] V →L[ℝ] E) (B : ℝ) :
    0 ≤ dnCost K₀ D B :=
  mul_nonneg (lapseCost_nonneg _) (productCost_nonneg _ _ _)

theorem mixed_dn (D : ListSpace 1 →L[ℝ] V →L[ℝ] E) {f : PlaneEvent → V}
    (hf : energy s f ≤ ENNReal.ofReal (B*η)) :
    mixed C s (fun z => D (A.setting.list (BroadFace.Chart.dP A.setting.n) z) (f z)) ≤
      ENNReal.ofReal (dnCost K₀ D B * η^2) := by
  refine (mixed_congr C ?_).trans_le (mixed_lapse_product A D A.v_flat hf)
  filter_upwards [RaySup.mem_strip s] with z hz
  simp only [Hodge.Setting.list,A.dP_eq hz,map_smul,smul_apply]
  rfl

end Differential
end Curvature.Optical.Bootstrap.Resolvent
