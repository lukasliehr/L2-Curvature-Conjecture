import Curvature.LowReference.Words
import Curvature.Optical.Lapse.Potential.Tests

/-!
# Temporal derivatives of the potential on one leaf

For `st:a20-reference-potential:low`. The entries of the potential and their `T` derivatives are in
the class `𝒩` of the normal labels, hence in the energy space on every leaf. The coefficient and
spatial lemmas bound the seven input norms of the two-test lemma for the leaf volume, and the
comparison with the constant two gives them for `dx`. The two tests then bound `B`, `TB`, `dB` and
both orders of the mixed derivatives.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (lower sign sign_mul)
open Connection.Temporal (NormalProduct potentialCost potentialCost_pos)
open Framed (len len_continuous len_nonneg slice_smooth)
open Harmonic (X volumeMeasure)
open LowReference (ClassB ClassH ClassN arrayField)
open MetricWeights (Comparable)
open NormalizedPhase.Interval
open Sobolev (axis classicalGradient)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t : ℝ} (ht : t ∈ Icc 0 S)
  {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ} {f : ChartPoint → ℝ} {p : ℝ≥0∞}

/-! ### Classes of the entries -/

/-- Every ordered entry of the potential is in the class `𝒩`. -/
theorem potential_class (i : Fin 3) (α β : Fin 4) : ClassN 0 S fun z => D.B i z α β := by
  have hc (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 S) :
      Continuous fun x : X => lower (D.B i (t,x)) := by
    refine continuous_matrix fun α β => ?_
    exact continuous_const.mul (slice_smooth (D.smooth_B i α β) ht).continuous
  have h := D.jet.potential_entry D.jet_potential hc i α β
  refine (ClassN.mul (ClassB.const (sign α)) h).congr fun z _ => ?_
  change _ = sign α * (sign α * D.B i z α β)
  rw [← mul_assoc, sign_mul, one_mul]

/-- The derivative `T` preserves the class `𝒩`. -/
theorem rate_class (hf : ClassN 0 S f) : ClassN 0 S (D.dT f) :=
  (D.jet.wordN hf 1).congr fun _ hz => (LowReference.letter_zero D.toFramed hz f).symm

/-- The slices of the class `𝒩` are in the energy space. -/
theorem class_memLp (hf : ClassN 0 S f) (ht : t ∈ Icc 0 S) :
    MemLp (fun x : X => f (t,x)) 6 volume ∧
      MemLp (classicalGradient fun x : X => f (t,x)) 2 volume := by
  obtain ⟨F, -, he⟩ := hf.gradient.lebesgue 2 le_rfl
  exact ⟨hf.six t ht, (Lp.memLp (F t)).ae_eq (he t ht)⟩

theorem energy_entries : D.normalProduct.EnergyEntries (arrayField D.potentials) ht := by
  intro k
  have h := D.potential_class k.1 k.2.val.1 k.2.val.2
  have he : (fun x => D.jet.setting.timeArray (arrayField D.potentials ∘ D.normalProduct.chart.map)
      (D.normalProduct.leafMap ht x) k) = fun x : X => D.dT (D.potentials k) (t,x) := by
    funext x
    rw [D.time_array D.potentials_smooth]
    exact congrArg (D.dT (D.potentials k)) (D.leaf_point ht x)
  rw [he]
  exact ⟨(class_memLp h ht).1, (class_memLp h ht).2, class_memLp (D.rate_class h) ht⟩

/-! ### Norms for the Cartesian volume -/

include ht

theorem cartesian_comparable :
    Comparable (GlobalChart.metric (D.leafMetric t) cartesian) 2 := by
  rw [cartesian_metric]
  exact (D.flux ht).1

theorem volume_norm (hp : 1 ≤ p) {F : X → EuclideanSpace ℝ ι}
    (hF : ∀ x, F x = arrayField U (t,x)) :
    eLpNorm F p volume ≤ ENNReal.ofReal 4 * D.leafNorm t p U := by
  have h := (LeafInverse.scalar_norms cartesian (D.leaf_riemannian ht) one_le_two
    (D.cartesian_comparable ht) F hp).1
  have h₂ : (2:ℝ) ^ (3/2:ℝ) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (3/2:ℝ) ≤ 2)).trans ?_
    norm_num
  rw [← D.leaf_volume ht] at h
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h₂) (le_of_eq ?_))
  exact D.leafNorm_array hF

theorem lapse_volume_norm (hp : 1 ≤ p) :
    eLpNorm (classicalGradient fun x : X => D.n (t,x)) p volume ≤
      ENNReal.ofReal 4 * D.leafNorm t p (D.ds D.n) := by
  have hs : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun x : X => D.n (t,x) :=
    (slice_smooth D.lapse_smooth ht).contMDiff
  have h := (LeafInverse.coords_norms cartesian (D.leaf_riemannian ht) one_le_two
    (D.cartesian_comparable ht) (mvfderiv S₃ fun x : X => D.n (t,x)) hp).1
  rw [LeafInverse.coords_differential cartesian hs,
    LeafHessian.length_differential (D.leaf_riemannian ht)] at h
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) (le_of_eq ?_))
  rw [D.leafNorm_eq ht]
  refine congrArg (eLpNorm · p _) (funext fun x => ?_)
  exact D.differential_len D.lapse_smooth ht x

/-- The seven input norms of the two-test lemma. -/
theorem test_input {r : ℝ≥0∞} (hr : r ≠ ⊤) (h₂ : D.leafNorm t 2 D.pairs ≤ r)
    (h₃ : D.leafNorm t 3 D.pairs ≤ r) (h₆ : D.leafNorm t 6 D.pairs ≤ r)
    (hn : D.leafNorm t 3 (D.ds D.n) ≤ r) (h₀ : D.leafNorm t 6 D.pairs₀ ≤ r)
    (hT : D.leafNorm t 2 (D.dt D.pairs) ≤ r) (hB : D.leafNorm t 6 (D.d D.potentials) ≤ r) :
    D.normalProduct.LeafInput (arrayField D.potentials) ht (ENNReal.ofReal 4 * r) := by
  have hs (x : X) : D.jet.setting.spatialEntries (D.normalProduct.leafMap ht x) =
      arrayField D.pairs (t,x) :=
    (Framed.setting_spatialEntries (hm := D.maximal) _).trans
      (congrArg (arrayField D.pairs) (D.leaf_point ht x))
  have hf : D.jet.setting.spatialEntries = arrayField D.pairs ∘ D.normalProduct.chart.map :=
    funext fun q => Framed.setting_spatialEntries (hm := D.maximal) q
  have hq (p : ℝ≥0∞) : D.leafNorm t p (fun k : Unit × Pair => D.pairs₀ k.2) =
      D.leafNorm t p D.pairs₀ :=
    congrArg (eLpNorm · p (D.leaf t)) (funext fun x => Framed.temporal_unit (t,x))
  exact {
    finite := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr
    two := (D.volume_norm ht one_le_two hs).trans (mul_le_mul_right h₂ _)
    three := (D.volume_norm ht (by norm_num) hs).trans (mul_le_mul_right h₃ _)
    six := (D.volume_norm ht (by norm_num) hs).trans (mul_le_mul_right h₆ _)
    lapse := (D.lapse_volume_norm ht (by norm_num)).trans (mul_le_mul_right hn _)
    temporal := (D.volume_norm ht (by norm_num) fun x =>
      (Framed.setting_temporalEntries (hm := D.maximal) _).trans
        (congrArg (arrayField _) (D.leaf_point ht x))).trans
          (mul_le_mul_right ((hq 6).trans_le h₀) _)
    rate := (D.volume_norm ht one_le_two fun x => by
      rw [hf, D.time_array D.pairs_smooth]
      exact congrArg (arrayField _) (D.leaf_point ht x)).trans (mul_le_mul_right hT _)
    frame := (D.volume_norm ht (by norm_num) fun x => by
      rw [D.deriv_array D.potentials_smooth]
      exact congrArg (arrayField _) (D.leaf_point ht x)).trans (mul_le_mul_right hB _) }

end PotentialData

/-- The two tests on every leaf of a datum. The constant depends only on the fixed parameters. -/
theorem temporal_bound (P : PotentialParameters) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m : ℝ} (D : PotentialData P S m), m ≤ 1 → ∀ t ∈ Icc 0 S,
      D.leafNorm t 6 D.potentials + D.leafNorm t 6 (D.dt D.potentials) +
        D.leafNorm t 2 (D.d D.potentials) + D.leafNorm t 2 (D.d (D.dt D.potentials)) +
          D.leafNorm t 2 (D.dt (D.d D.potentials)) ≤ ENNReal.ofReal (C*m) := by
  obtain ⟨C₀, h₀, hC⟩ := coefficient_bounds P
  obtain ⟨C₁, h₁, hE⟩ := spatial_hessian P
  have hc₀ : 0 ≤ C₀ := zero_le_one.trans h₀
  have hc₁ : 0 ≤ C₁ := zero_le_one.trans h₁
  have hK : 1 ≤ 4*(C₁*C₀) := by nlinarith [mul_le_mul h₁ h₀ zero_le_one hc₁]
  refine ⟨max 1 (potentialCost (4*(C₁*C₀))), le_max_left _ _, fun {S m} D hm t ht => ?_⟩
  have hm₀ := D.size.le
  have hr : ENNReal.ofReal (C₀*m) ≤ ENNReal.ofReal (C₁*C₀*m) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hm₀)
    exact le_mul_of_one_le_left hc₀ h₁
  have h (p : ℝ≥0∞) (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
      D.leafNorm t p D.pairs ≤ ENNReal.ofReal (C₀*m) :=
    (split_le (split_le (hC D hm t ht p hp)).1).2
  obtain ⟨k, k₆⟩ := split_le (hC D hm t ht 2 ⟨le_rfl, by norm_num⟩)
  obtain ⟨k, k₅⟩ := split_le k
  obtain ⟨k, k₄⟩ := split_le k
  obtain ⟨k, k₃⟩ := split_le k
  obtain ⟨-, k₂⟩ := split_le k
  have hB : D.leafNorm t 6 (D.d D.potentials) ≤ ENNReal.ofReal (C₁*C₀*m) := by
    refine (le_self_add.trans le_self_add).trans (((hE D hm).2 t ht).1.trans ?_)
    rw [mul_assoc, ENNReal.ofReal_mul hc₁]
    exact mul_le_mul_right k₂ _
  have hI := D.test_input ht ENNReal.ofReal_ne_top (k₅.trans hr)
    ((h 3 ⟨by norm_num, by norm_num⟩).trans hr) ((h 6 ⟨by norm_num, le_rfl⟩).trans hr)
      (k₆.trans hr) (k₄.trans hr) (k₃.trans hr) hB
  rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc] at hI
  have hP := NormalProduct.potential_bound (N := D.normalProduct)
    (D.smooth_array D.potentials_smooth) D.curl_tests (fun z hz => (D.lapse z hz).2) D.length ht
      (D.leaf_metric ht) (fun x => (D.lapse (t,x) ⟨ht, mem_univ x⟩).1) (D.energy_entries ht)
        hK hm₀ hm hI
  rw [D.potentialNorms_eq ht] at hP
  exact hP.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₀))

end Curvature.Optical.Lapse
