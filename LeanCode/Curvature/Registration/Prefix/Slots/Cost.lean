import Curvature.Registration.Prefix.Slots.Error
import Curvature.Regional.Background

/-!
# Scalar costs on one reference slice

For `jet:slot`, a factor with cost n is controlled by a numerical
multiple of D n. Multiplication adds the two costs by the majorant
test. This form of the argument makes no division by a size and
works for zero data.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


open MeasureTheory
open Harmonic (X)

def onSlice (f : Field.{u}) (R : UnitSlab.{u} true) (t : ℝ) (x : X) :=
  f R (R.Y (t,x))

structure Slice (R : UnitSlab true) (t : ℝ) (μ : Measure X) (s : ℕ) (D : ℕ → ℝ) (K : ℝ) : Prop where
  time : t ∈ SpatialCap.times
  nonnegative : ∀ n ≤ s, 0 ≤ D n
  product : ∀ m n, m+n ≤ s → D m * D n ≤ K * D (m+n)
  low : ∀ n ≤ s, ∀ (w : Word n) (i j k : Slot),
    eLpNorm (onSlice (A w i j k) R t) 6 μ ≤ ENNReal.ofReal (K*D n)
  high : ∀ n, n+1 ≤ s → ∀ (w : Word n) (i j k : Slot),
    eLpNorm (onSlice (A w i j k) R t) ⊤ μ ≤ ENNReal.ofReal (K*D (n+1))
  temporal : ∀ n, n+1 ≤ s → ∀ (w : Word n) (i : Spatial) (j k : Slot),
    eLpNorm (onSlice (TA w i j k) R t) 6 μ ≤ ENNReal.ofReal (K*D (n+1))
  linear : ∀ n, 1 ≤ n → n ≤ s → ∀ (w : Word n) (a : Slot) (i : Spatial) (j k : Slot),
    eLpNorm (onSlice (d a (residual w i j k)) R t) 3 μ ≤ ENNReal.ofReal (K*D n)

variable {f g : Field.{u}} {p q r : ℝ≥0∞} {m n : ℕ}

theorem Smooth.measurable (hf : Smooth f) (R : UnitSlab true) {t : ℝ}
    (ht : t ∈ SpatialCap.times) (μ : Measure X) :
    AEStronglyMeasurable (onSlice f R t) μ := by
  have hc : Continuous (fun x => R.Y (t,x)) :=
    R.Y_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht,trivial⟩)
  exact ((hf R).mdifferentiable.continuous.comp hc).aestronglyMeasurable

def Cost (n : ℕ) (p : ℝ≥0∞) (f : Field.{u}) :=
  ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (R : UnitSlab.{u} true) (t : ℝ) (μ : Measure X) (s : ℕ) (D : ℕ → ℝ),
      Slice R t μ s D K → n ≤ s →
      eLpNorm (onSlice f R t) p μ ≤ ENNReal.ofReal (B*D n)

theorem Cost.zero (n : ℕ) (p : ℝ≥0∞) : Cost n p (0 : Field.{u}) := by
  intro K _
  exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ => by change eLpNorm (0 : X → ℝ) p _ ≤ _; simp⟩

theorem Cost.add (hp : 1 ≤ p) (h : Cost n p f) (k : Cost n p g)
    (hf : Smooth f) (hg : Smooth g) : Cost n p (f+g) := by
  intro K hK
  obtain ⟨B,hB,hb⟩ := h K hK
  obtain ⟨C,hC,hc⟩ := k K hK
  refine ⟨B+C,add_nonneg hB hC,fun R t μ s D hs hn => ?_⟩
  have hd := hs.nonnegative n hn
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg hB hd) (mul_nonneg hC hd)]
  exact (eLpNorm_add_le (hf.measurable R hs.time μ) (hg.measurable R hs.time μ) hp).trans
    (add_le_add (hb R t μ s D hs hn) (hc R t μ s D hs hn))

theorem Cost.scale (c : ℝ) (h : Cost n p f) : Cost n p (c • f) := by
  intro K hK
  obtain ⟨B,hB,hb⟩ := h K hK
  refine ⟨‖c‖*B,by positivity,fun R t μ s D hs hn => ?_⟩
  change eLpNorm (c • onSlice f R t) p μ ≤ _
  rw [eLpNorm_const_smul,mul_assoc,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
  exact mul_le_mul_right (hb R t μ s D hs hn) _

theorem Cost.mul [ENNReal.HolderTriple p q r] (h : Cost m p f) (k : Cost n q g)
    (hf : Smooth f) (hg : Smooth g) : Cost (m+n) r (f*g) := by
  intro K hK
  obtain ⟨B,hB,hb⟩ := h K hK
  obtain ⟨C,hC,hc⟩ := k K hK
  refine ⟨B*C*K,by positivity,fun R t μ s D hs hn => ?_⟩
  have hm : m ≤ s := by omega
  have hn' : n ≤ s := by omega
  refine (Regional.Background.scalar_holder (p := p) (q := q) (r := r)
    (hf.measurable R hs.time μ) (hg.measurable R hs.time μ)).trans
      ((mul_le_mul' (hb R t μ s D hs hm) (hc R t μ s D hs hn')).trans ?_)
  rw [← ENNReal.ofReal_mul (mul_nonneg hB (hs.nonnegative m hm))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = B*C * (D m * D n) := by ring
    _ ≤ B*C * (K * D (m+n)) :=
      mul_le_mul_of_nonneg_left (hs.product _ _ hn) (mul_nonneg hB hC)
    _ = _ := (mul_assoc ..).symm

end Curvature.Registration.Prefix.Slots
