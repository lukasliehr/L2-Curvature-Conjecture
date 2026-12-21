import Curvature.Hilbert.NFAtlas.Induction

/-!
# Integrable pointwise majorants in the original coordinates

After the pointwise induction of Lemma 6.36 the scale is one.
Each bound is linear in a weight made out of intrinsic fields
with finite second norm.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

def high (q : ℕ) (W B : ℝ) := metricCost q W B (q+1)

theorem high_one (q : ℕ) (W B : ℝ) : 1 ≤ high q W B :=
  (base_one W).trans (metricCost_ge _ _ _ _)

def kSize (q : ℕ) (W B : ℝ) :=
  covCost (high q W B) q 2 * (↑(q+2:ℕ) * B)

def nSize (q : ℕ) (W B : ℝ) :=
  covCost (high q W B) q 1 * (↑(q+1:ℕ) * B)

def sourceSize (q : ℕ) (W B : ℝ) := growth q q (high q W B) B

theorem kSize_nonneg (q : ℕ) (W : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    0 ≤ kSize q W B :=
  mul_nonneg (zero_le_one.trans (covCost_one (zero_le_one.trans (high_one _ _ _)) _ _))
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hb))

theorem nSize_nonneg (q : ℕ) (W : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    0 ≤ nSize q W B :=
  mul_nonneg (zero_le_one.trans (covCost_one (zero_le_one.trans (high_one _ _ _)) _ _))
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hb))

theorem sourceSize_nonneg (q : ℕ) (W : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    0 ≤ sourceSize q W B :=
  growth_nonneg _ _ (zero_le_one.trans (high_one _ _ _)) (zero_le_one.trans hb)

theorem weighted_two {f w : X → ℝ} {D : Region} {C K : ℝ}
    (hw : Bounded D K w) (hc : 0 ≤ C) (h : ∀ x ∈ D, |f x| ≤ C * w x) :
    eLpNorm f 2 (vol D) ≤ ENNReal.ofReal (C * K) := by
  rw [ENNReal.ofReal_mul hc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _).trans (mul_le_mul_right hw.2 _)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact (h x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} (a b : Fin 3)

def unit (i : Fin (N+1)) (hx : x ∈ Ω i) (A : Atlas M N) : Site where
  U := (A.chart i).target
  x := x
  L := 1
  isOpen := (A.chart i).open_target
  mem := A.subset i hx
  one := le_rfl

include ht in
theorem metric_unit (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (hx : x ∈ Ω i) :
    MetricJet (unit i hx A) (q+1) (high q W B) (metricMatrix (A.chart i) (F.g t)) := by
  refine ⟨Harmonic.smooth_metricMatrix (F.metric t ht) (A.atlas i),
    Harmonic.metricMatrix_two (F.metric t ht) (A.atlas i),high_one _ _ _,fun a b =>
      ⟨metric_smooth F t ht i a b,?_⟩,fun a b =>
        (matrix_bounds F t ht i h (A.subset i hx) a b).2.trans (metricCost_ge _ _ _ _)⟩
  intro α hα
  have hh := pointwise F h hB hi (le_refl (q+1)) t ht i x hx α hα a b
  change |classicalPartial α (metricEntry F i a b t) x| ≤ high q W B * (1:ℝ)^degree α
  rw [one_pow,mul_one]
  exact hh

include ht in
theorem k_two (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    {α : Index} (hα : degree α ≤ q) :
    eLpNorm (classicalPartial α (kEntry F i a b t)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (kSize q W B) := by
  have hc := zero_le_one.trans (covCost_one (zero_le_one.trans (high_one q W B)) q 2)
  refine weighted_two (kWeight_bounded F t ht i hi hB) hc fun x hx => ?_
  have hG := (metric_unit F t ht i h hB hi hx).lower (Nat.le_succ q)
  have he := (k_jet F t ht i a b (p := unit i hx A) rfl hG (Nat.le_succ q)).bound α hα
  simpa only [unit,one_pow,mul_one] using he

include ht in
theorem n_two (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    {α : Index} (hα : degree α ≤ q) :
    eLpNorm (classicalPartial α (part a (lapseEntry F i t))) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (nSize q W B) := by
  have hc := zero_le_one.trans (covCost_one (zero_le_one.trans (high_one q W B)) q 1)
  refine weighted_two (nWeight_bounded F t ht i hi hB) hc fun x hx => ?_
  have hG := (metric_unit F t ht i h hB hi hx).lower (Nat.le_succ q)
  have he := (dn_jet F t ht i a (p := unit i hx A) rfl hG).bound α hα
  simpa only [unit,one_pow,mul_one] using he

include ht in
theorem source_two (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    {α : Index} (hα : degree α ≤ q+1) :
    eLpNorm (classicalPartial α (source F i a b t)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (sourceSize q W B) := by
  have hc := sourceCost_nonneg (zero_le_one.trans (high_one q W B)) (zero_le_one.trans hB) (q+1)
  refine weighted_two (kWeight_bounded F t ht i hi hB) hc fun x hx => ?_
  have hG := metric_unit F t ht i h hB hi hx
  have he := (source_jet F t ht i a b (p := unit i hx A) rfl hx hG le_rfl hB hi).bound α hα
  simpa only [unit,one_pow,mul_one] using he

end NFAtlas
end Curvature.ClassicalLapse
