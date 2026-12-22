import Curvature.Initial.NormalLapseEstimate.Basic
import Curvature.Initial.FirstOrder.Chart

/-!
# Unweighted bounds on a truncated product

The auxiliary bounds record measurability and retain a real
constant. Slice evaluation is used only at times at which the
horizontal L² classes exist.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open FirstOrder (product)
open PlanarHeat (measure)

structure Estimate {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    (f : X → ℝ) (A : ℝ) : Prop where
  measurable : AEStronglyMeasurable f μ
  nonneg : 0 ≤ A
  bound : eLpNorm f p μ ≤ ENNReal.ofReal A

namespace Estimate
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {f g : X → ℝ}
    {A B : ℝ}

theorem mem (h : Estimate μ p f A) : MemLp f p μ :=
  ⟨h.measurable,h.bound.trans_lt ENNReal.ofReal_lt_top⟩

theorem cost (h : Estimate μ p f A) : lpNorm f p μ ≤ A := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.bound
  rwa [toReal_eLpNorm h.measurable,ENNReal.toReal_ofReal h.nonneg] at he

theorem enlarge (h : Estimate μ p f A) (he : A ≤ B) : Estimate μ p f B :=
  ⟨h.measurable,h.nonneg.trans he,h.bound.trans (ENNReal.ofReal_le_ofReal he)⟩

theorem add (h : Estimate μ p f A) (k : Estimate μ p g B) (hp : 1 ≤ p := by norm_num) :
    Estimate μ p (fun x => f x + g x) (A+B) := by
  refine ⟨h.measurable.add k.measurable,add_nonneg h.nonneg k.nonneg,?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (eLpNorm_add_le h.measurable k.measurable hp).trans (add_le_add h.bound k.bound)

theorem scale (h : Estimate μ p f A) (hB : 0 ≤ B) :
    Estimate μ p (fun x => B * f x) (B*A) := by
  refine ⟨aestronglyMeasurable_const.mul h.measurable,mul_nonneg hB h.nonneg,?_⟩
  rw [ENNReal.ofReal_mul hB]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := B) (g := f) (.of_forall fun x => by
    rw [norm_mul,Real.norm_of_nonneg hB]) p).trans (mul_le_mul_right h.bound _)

theorem square (h : Estimate μ 4 f A) : Estimate μ 2 (fun x => f x ^ 2) (A^2) := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  simp only [sq]
  refine ⟨h.measurable.mul h.measurable,mul_nonneg h.nonneg h.nonneg,?_⟩
  rw [ENNReal.ofReal_mul h.nonneg]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    h.measurable h.measurable).trans (mul_le_mul' h.bound h.bound)

theorem dominated (h : Estimate μ p f A) (hg : AEStronglyMeasurable g μ)
    (he : ∀ᵐ x ∂μ, |g x| ≤ f x) : Estimate μ p g A :=
  ⟨hg,h.nonneg,(eLpNorm_mono_ae (he.mono fun x hx => by
    simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self _))).trans h.bound⟩

end Estimate

def slice (u : Label → ℝ) (s : ℝ) := eLpNorm (fun y => u (s,y)) 2 volume

abbrev Two (b : ℝ) (u : Label → ℝ) (A : ℝ) := Estimate (product b) 2 u A

abbrev Four (b : ℝ) (u : Label → ℝ) (A : ℝ) :=
  ∀ s ∈ times b, Estimate volume 4 (fun y => u (s,y)) A

variable {b A B : ℝ} {u v : Label → ℝ}

private theorem norm_square {X E : Type*} [MeasurableSpace X] [ENorm E]
    (μ : Measure X) (f : X → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

theorem slice_measurable (h : Two b u A) : AEMeasurable (slice u) (measure b) := by
  have hm := h.measurable
  rw [FirstOrder.product_eq] at hm
  change AEMeasurable (fun s => eLpNorm (fun y => u (s,y)) 2 volume) (measure b)
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  exact ((hm.enorm.pow_const _).lintegral_prod_right').pow_const _

theorem slice_bound (h : Two b u A) : eLpNorm (slice u) 2 (measure b) ≤ ENNReal.ofReal A := by
  refine le_trans (le_of_eq ?_) h.bound
  have hm := h.measurable
  rw [FirstOrder.product_eq] at hm ⊢
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective
  dsimp only
  rw [norm_square,norm_square,lintegral_prod _ (hm.enorm.pow_const (2:ℕ))]
  exact lintegral_congr fun s => by rw [enorm_eq_self,slice,norm_square]

theorem slice_ae (h : Two b u A) :
    ∀ᵐ s ∂measure b, MemLp (fun y => u (s,y)) 2 volume := by
  have hm := h.measurable
  rw [FirstOrder.product_eq] at hm
  have he := slice_bound h
  have hf : (∫⁻ s, ‖slice u s‖ₑ ^ 2 ∂measure b) < ⊤ := by
    rw [← norm_square]
    exact ENNReal.pow_lt_top (he.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [hm.prodMk_left,ae_lt_top' ((slice_measurable h).enorm.pow_const (2:ℕ)) hf.ne]
    with s hs ht
  refine ⟨hs,lt_top_iff_ne_top.mpr fun h => ?_⟩
  exact ht.ne (by rw [enorm_eq_self,slice,h]; simp)

end Curvature.Initial.NormalLapseEstimate
