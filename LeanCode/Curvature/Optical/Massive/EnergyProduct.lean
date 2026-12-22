import Curvature.Optical.Massive.EnergyProduct.Area
import Curvature.Optical.Massive.EnergyProduct.Components
import Curvature.Optical.Massive.EnergySpace.Data

/-!
# An energy field times a form-domain field

Lemma `st:fm110-2:energy-product`. Use the real entries of any three
finite sums of tensor types. The second input requires only the
spatial form-domain condition and the output has its prescribed
pointwise projection. The constant uses no further smallness.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.EnergyProduct

open Sharp (X Cutoff slab time)
open Sharp.Euclidean (energy)
open EnergySpace (clock clock_eq)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s C₀ h η : ℝ} {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {p q : ι → ℕ} {a d : κ → ℕ} {r l : τ → ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def cost (C₀ : ℝ) (p q : ι → ℕ) (a d : κ → ℕ) :=
  flatCost (finrank ℝ (Ambient p q)) (finrank ℝ (Ambient a d)) *
    (2 * EnergySpace.cost C₀ p q) * bound (4*C₀) a d 1

theorem cost_pos (C₀ : ℝ) (p q : ι → ℕ) (a d : κ → ℕ) : 0 < cost C₀ p q a d := by
  exact mul_pos (mul_pos (flatCost_pos _ _) (mul_pos two_pos
    (EnergySpace.cost_pos C₀ p q))) (zero_lt_one.trans_le bound_ge)

variable (C : Cutoff) {F : Family C₀ h η s} {P : F.Bundle p q} {R : F.Bundle a d}
    {T : F.Bundle r l} {f : Base → Ambient p q} {g : Base → Ambient a d}
    {U : ℝ → First (Ambient a d)} (b : Ambient p q →L[ℝ] Ambient a d →L[ℝ] Ambient r l)

def Maps (P : F.Bundle p q) (R : F.Bundle a d) (T : F.Bundle r l)
    (b : Ambient p q →L[ℝ] Ambient a d →L[ℝ] Ambient r l) :=
  ∀ t x u v, (P t).P x u = u → (R t).P x v = v → (T t).P x (b u v) = b u v

theorem projected (hb : Maps P R T b) (hf : Fixed F P f) (hg : Fixed F R g) :
    Fixed F T (fun z => b (f z) (g z)) := by
  filter_upwards [hf,hg] with t ht ht'
  filter_upwards [ht,ht'] with x hx hx'
  exact hb _ _ _ _ hx hx'

theorem valid (hb : Maps P R T b) (hf : Fixed F P f) (hg : Fixed F R g)
    (hv : MemLp (fun z => b (f z) (g z)) 2 (slab s)) :
    F.Valid T .two (restrict s (fun z => b (f z) (g z))) := by
  refine ⟨(admissible hv.1 (EnergySpace.slice_ae hv)).canonical,?_⟩
  have hh := ae_time (projected b hb hf hg)
  unfold Family.Constrained Required
  apply hh.mono
  intro t ht
  apply (F.slice t).leaf.P.ae_iff.mpr
  filter_upwards [ht] with x hx
  rw [clock_eq] at hx
  exact (T t).mem.mpr hx

theorem product_bound (D : EnergySpace.Data F P f) (hU : EnergySpace.Spatial s g U)
    (hm : AEStronglyMeasurable g (slab s)) (hr : Fixed F R g) :
    let v := fun z => b (f z) (g z)
    MemLp v 2 (slab s) ∧ eLpNorm v 2 (slab s) + Xq C .two (restrict s v) ≤
      ENNReal.ofReal (cost C₀ p q a d) * ‖b‖ₑ * D.size * spatialNorm F R g := by
  intro v
  obtain ⟨hv,he⟩ := components C b F.time.1 D.components hm hU
  have hi := (D.components.energy_bounds F.time.1).2.trans (mul_le_mul_right D.lower _)
  have hj := (area_comparison F R hU hr).1
  refine ⟨hv,he.trans ((mul_le_mul' (mul_le_mul_right hi _) hj).trans_eq ?_)⟩
  have hh := flatCost_pos (finrank ℝ (Ambient p q)) (finrank ℝ (Ambient a d))
  have hk := EnergySpace.cost_pos C₀ p q
  rw [cost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hh.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ring

theorem energy_product (D : EnergySpace.Data F P f) (hU : EnergySpace.Spatial s g U)
    (hm : AEStronglyMeasurable g (slab s)) (hr : Fixed F R g) (hb : Maps P R T b) :
    let v := fun z => b (f z) (g z)
    MemLp v 2 (slab s) ∧ F.Valid T .two (restrict s v) ∧
    eLpNorm v 2 (slab s) + Xq C .two (restrict s v) ≤
      ENNReal.ofReal (cost C₀ p q a d) * ‖b‖ₑ * D.size * spatialNorm F R g := by
  obtain ⟨hv,he⟩ := product_bound C b D hU hm hr
  exact ⟨hv,valid b hb D.fixed hr hv,he⟩

end Curvature.Optical.Massive.EnergyProduct
