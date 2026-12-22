import Curvature.Optical.Massive.Correction.Bilinear.Lapse
import Curvature.Optical.Massive.EnergyProduct.Components

/-!
# Bulk sums of component products

The joint fields live on the ordinary slab. The Fourier norms
use their restrictions to the closed time subtype. The same
representatives are used for both estimates throughout.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X time slab Cutoff)
open Sharp.Euclidean (energy)
open EnergyProduct (Base restrict fourier_eq First)
open Planar.Bands (realFourier measurable_realFourier)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {C : Cutoff}
    {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f g : Base → V} {A B : ℝ} {R S : ℝ≥0∞}

theorem Xq_sub (C : Cutoff) (hf : MemLp f 2 (slab s)) (hg : MemLp g 2 (slab s)) :
    Xq C .two (restrict s (f-g)) ≤ Xq C .two (restrict s f) + Xq C .two (restrict s g) := by
  rw [fourier_eq C (hf.sub hg),fourier_eq C hf,fourier_eq C hg,
    realFourier,realFourier,realFourier,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_sub_le
    (measurable_realFourier C hf.1 i) (measurable_realFourier C hg.1 i) (by norm_num))
  filter_upwards [EnergySpace.slice_ae hf,EnergySpace.slice_ae hg] with t ht hu
  have he : slice volume (f-g) t = slice volume f t - slice volume g t :=
    slice_of_ae ((ht.sub hu).symm.trans (Lp.coeFn_sub _ _).symm)
  simp only [he,map_sub,Pi.sub_apply]

structure Estimate (C : Cutoff) (s : ℝ) (f : Base → V) (A : ℝ) (R : ℝ≥0∞) : Prop where
  nonneg : 0 ≤ A
  mem : MemLp f 2 (slab s)
  bound : eLpNorm f 2 (slab s) + Xq C .two (restrict s f) ≤ ENNReal.ofReal A * R

def factor (L : U →L[ℝ] V →L[ℝ] W) :=
  EnergyProduct.flatCost (finrank ℝ U) (finrank ℝ V) * ‖L‖

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem factor_nonneg (L : U →L[ℝ] V →L[ℝ] W) : 0 ≤ factor L :=
  mul_nonneg (EnergyProduct.flatCost_pos _ _).le (norm_nonneg L)

namespace Estimate

theorem product (C : Cutoff) (L : U →L[ℝ] V →L[ℝ] W) {u : Base → U}
    (hs : 0 < s) (hu : EnergySpace.Components s u) (hf : AEStronglyMeasurable f (slab s))
    {v : ℝ → First V} (hv : EnergySpace.Spatial s f v)
    (hr : energy s u ≤ R) (hs' : eLpNorm v 2 (time s) ≤ S) :
    Estimate C s (fun z => L (u z) (f z)) (factor L) (R*S) := by
  obtain ⟨hm,hb⟩ := EnergyProduct.components C L hs hu hf hv
  refine ⟨factor_nonneg L,hm,hb.trans ?_⟩
  rw [factor,ENNReal.ofReal_mul (EnergyProduct.flatCost_pos _ _).le,ofReal_norm L,
    mul_assoc (_ * _) (energy s u)]
  exact mul_le_mul_right (mul_le_mul' hr hs') _

theorem sub (hf : Estimate C s f A R) (hg : Estimate C s g B R) :
    Estimate C s (f-g) (A+B) R := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.mem.sub hg.mem,
    (add_le_add (eLpNorm_sub_le hf.mem.1 hg.mem.1 (by norm_num))
      (Xq_sub C hf.mem hg.mem)).trans ?_⟩
  rw [add_add_add_comm,ENNReal.ofReal_add hf.nonneg hg.nonneg,add_mul]
  exact add_le_add hf.bound hg.bound

theorem post (hf : Estimate C s f A R) (L : V →L[ℝ] W) :
    MemLp (L ∘ f) 2 (slab s) ∧
    eLpNorm f 2 (slab s) + Xq C .two (restrict s f) + Xq C .two (restrict s (L ∘ f)) ≤
      ENNReal.ofReal ((1+‖L‖)*A) * R := by
  have h := EnergyProduct.admissible hf.mem.1 (EnergySpace.slice_ae hf.mem)
  have he : Xq C .two (restrict s (L ∘ f)) ≤ ‖L‖ₑ * Xq C .two (restrict s f) := by
    change Xq C .two (L ∘ restrict s f) ≤ _
    rw [Xq_eq C (h.map L),Xq_eq C h]
    exact Arrays.realX_map C L _
  refine ⟨hf.mem.of_le_mul (c := ‖L‖) (L.continuous.comp_aestronglyMeasurable hf.mem.1)
    (.of_forall fun z => L.le_opNorm (f z)),?_⟩
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+‖L‖),
    ENNReal.ofReal_add zero_le_one (norm_nonneg L),ENNReal.ofReal_one,ofReal_norm,
    mul_assoc,add_mul,one_mul]
  exact add_le_add hf.bound (he.trans (mul_le_mul_right (le_add_self.trans hf.bound) _))

end Estimate

def lapseCost (C₀ : ℝ) := C₀ + Multiplier.cost * (3*C₀)

theorem lapseCost_nonneg {C₀ : ℝ} (h : 1 ≤ C₀) : 0 ≤ lapseCost C₀ := by
  unfold lapseCost
  have := Multiplier.cost_pos
  positivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η : ℝ} (F : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)

include hc in
theorem Estimate.lapse (hf : Estimate C s f A R) :
    Estimate C s (fun z => F.n z • f z) (lapseCost C₀ * A) R := by
  obtain ⟨hm,hn,hx⟩ := lapse_product F hc C hf.mem
  have h₀ := zero_le_one.trans F.one
  have ha := Multiplier.cost_pos
  refine ⟨mul_nonneg (lapseCost_nonneg F.one) hf.nonneg,hm,(add_le_add hn hx).trans ?_⟩
  rw [ENNReal.ofReal_mul (lapseCost_nonneg F.one),mul_assoc _ (ENNReal.ofReal A) R,lapseCost,
    ENNReal.ofReal_add h₀ (by positivity),ENNReal.ofReal_mul ha.le,add_mul]
  exact add_le_add (mul_le_mul_right (le_self_add.trans hf.bound) _)
    (mul_le_mul_right (le_add_self.trans hf.bound) _)

end Curvature.Optical.Massive.Correction.Bilinear
