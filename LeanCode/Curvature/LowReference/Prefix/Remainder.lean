import Curvature.LowReference.Prefix.RemainderInitial
import Curvature.LowReference.Prefix.RemainderPath
import Curvature.Optical.Lapse.Potential.Remainder

/-!
# Potential and curl remainder estimates on a prefix

Lemma `st:fd180-2:remainder`. For the low choices of a prepared prefix the elliptic parameters, the
threshold of the low potential theorem and the one of the remainder theorem are fixed. Below them
the actual potential B has the mixed low norms of size `m = Mε`, on every leaf too, its entries are
continuous in the common graph with initial graph norm of size ε, and the remainder
`E₀ = A - curl B` is quadratic in m.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Fields (mixed_top_of_leaf mixed_two_le)
open Optical.Lapse.Framed (len)
open Optical.NormalizedPhase.Interval
open ProductSlab (RealPath chartWeight)
open Restart.Completed (Graph)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The sum of `‖TB‖₆, ‖dB‖₆` and of `‖dB‖₂, ‖d²B‖₂, ‖∇²B‖₂, ‖dTB‖₂, ‖TdB‖₂` for a norm `F q` of
finite arrays of functions on the product. -/
def Record.potentialNorms {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)
    (F : ℝ≥0∞ → ∀ {ι : Type} [Fintype ι], (ι → ChartPoint → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  let B := N.datum.framed
  let U := N.potentials
  F 6 (B.dt U) + F 6 (B.d U) + (F 2 (B.d U) + F 2 (B.d (B.d U)) + F 2 (B.hessians U) +
    F 2 (B.d (B.dt U)) + F 2 (B.dt (B.d U)))

/-- The conclusions of Lemma `st:fd180-2:remainder` for one prefix with the constant `C`, where
`m = Mε`. -/
structure Prefix.RemainderBounds {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (C : ℝ) : Prop where
  /-- `‖TB,dB‖_{L^∞_tL⁶} + ‖dB,d²B,∇²B,dTB,TdB‖_{L^∞_tL²} ≤ Cm`. -/
  mixed : N.record.potentialNorms (fun q => N.record.datum.framed.mixed ⊤ q) ≤
    ENNReal.ofReal (C*(M*ε))
  /-- The same sum of slice norms at each `t ∈ [0,S]`. -/
  leaf : ∀ t ∈ Icc 0 N.record.S,
    N.record.potentialNorms (fun q => N.record.datum.framed.leafSize t q) ≤
      ENNReal.ofReal (C*(M*ε))
  /-- `‖ΔB + ∑ a_i e_i B‖_{2,t} ≤ Cm` on every leaf. -/
  wave : ∀ t ∈ Icc 0 N.record.S, N.record.datum.framed.leafSize t 2
    (fun a => N.record.datum.framed.spatialWave (N.record.potentials a)) ≤ ENNReal.ofReal (C*(M*ε))
  /-- Each entry of `(B,TB)` is a continuous path in the common graph at the weight of the record,
  and the sum of the graph norms of the entries at the cap 0 is at most `Cε`. -/
  path : ∃ y : Fin 3 × Pair → C(Icc 0 N.record.S, Graph (chartWeight Q.wave.η)),
    (∀ a, RealPath N.record.datum.geometry.labelled.toFramed N.record.datum.geometry.labelled.full
      (N.record.potentials a ∘ incl) (y a)) ∧
    ∑ a, N.optical.wave.chart.cap ⟨0,le_rfl,N.record.length.1.le⟩
      (y a ⟨0,le_rfl,N.record.length.1.le⟩) ≤ C*ε
  /-- `‖E₀‖_{L^∞_tL⁶} + ‖dE₀‖_{L^∞_t(L²∩L³)} + ‖d²E₀‖_{L^∞_tL^{3/2}} ≤ Cm²`, with the sum of both
  norms on each slice for the intersection. -/
  remainder : N.record.datum.framed.mixed ⊤ 6 N.record.remainder +
      eLpNorm (fun t => N.record.datum.framed.leafSize t 2
          (N.record.datum.framed.d N.record.remainder) +
        N.record.datum.framed.leafSize t 3 (N.record.datum.framed.d N.record.remainder)) ⊤
        (volume.restrict (Icc 0 N.record.S)) +
      N.record.datum.framed.mixed ⊤ (3/2)
        (N.record.datum.framed.d (N.record.datum.framed.d N.record.remainder)) ≤
    ENNReal.ofReal (C*(M*ε)^2)
  /-- The same sum of the slice norms of `E₀` on every leaf. -/
  remainder_leaf : ∀ t ∈ Icc 0 N.record.S,
    N.record.datum.framed.leafSize t 6 N.record.remainder +
      (N.record.datum.framed.leafSize t 2 (N.record.datum.framed.d N.record.remainder) +
        N.record.datum.framed.leafSize t 3 (N.record.datum.framed.d N.record.remainder)) +
      N.record.datum.framed.leafSize t (3/2)
        (N.record.datum.framed.d (N.record.datum.framed.d N.record.remainder)) ≤
    ENNReal.ofReal (C*(M*ε)^2)
  /-- The ordinary pointwise bound `|E₀| ≤ Cm²`. -/
  pointwise : ∀ z ∈ slab N.record.S, len N.record.remainder z ≤ C*(M*ε)^2
  /-- `e_rem ≤ C√S m²`. -/
  norm : N.record.remainderNorm ≤ ENNReal.ofReal (C*√N.record.S*(M*ε)^2)
  /-- The supremum of `|dA|` on the product is finite. -/
  bounded : ∃ K : ℝ, ∀ z ∈ slab N.record.S,
    len (N.record.datum.framed.d N.record.datum.framed.pairs) z ≤ K

private theorem low_part (a b c s w : ℝ≥0∞) : b + c + s ≤ a + b + c + s + w := by
  refine (le_add_self (a := b + c + s) (b := a)).trans (le_self_add.trans_eq (b := _ + w) ?_)
  ring

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε} {P : PotentialParameters}

/-- The potential datum of the elliptic lemma has the entries of B and the remainder `E₀`. -/
theorem Record.EllipticBounds.potentials_eq (H : N.EllipticBounds P) :
    H.potentialData.potentials = N.potentials ∧ H.potentialData.remainder = N.remainder := by
  have h : H.potentialData.potentials = N.potentials :=
    funext fun a => funext fun z => H.potential_entry a z
  refine ⟨h,funext fun a => funext fun z => ?_⟩
  rw [PotentialData.remainder,h]
  rfl

private theorem cap_arithmetic {a b d t : ℝ≥0∞} {C₀ v s : ℝ} (hC₀ : 0 ≤ C₀) (hv : 0 ≤ v)
    (hs : ENNReal.ofReal s ≤ 18*(b + t + d)) (h : b ≤ ENNReal.ofReal C₀ * a)
    (hi : a + d + t ≤ ENNReal.ofReal v) : s ≤ 18*(C₀*v + v + v) := by
  have hw : 0 ≤ C₀*v := mul_nonneg hC₀ hv
  obtain ⟨h₂,h₃⟩ := split_le hi
  obtain ⟨h₂,h₄⟩ := split_le h₂
  have h₆ : b ≤ ENNReal.ofReal (C₀*v) :=
    (h.trans (mul_le_mul_right h₂ _)).trans_eq (ENNReal.ofReal_mul hC₀).symm
  have h₇ : ENNReal.ofReal s ≤ ENNReal.ofReal (18*(C₀*v + v + v)) := by
    refine (hs.trans (mul_le_mul_right (add_le_add (add_le_add h₆ h₃) h₄) 18)).trans_eq ?_
    rw [← ENNReal.ofReal_add hw hv,← ENNReal.ofReal_add (add_nonneg hw hv) hv,
      ENNReal.ofReal_mul (p := 18) (by norm_num),ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg hw hv) hv))).mp h₇

/-- The sum of the initial graph norms of the 18 entries. The Hessians at the cap are controlled by
`dA(0)`, and the initial inequality bounds `dA`, `dB` and `dTB`. -/
theorem WaveRecord.cap_zero_sum {w : WaveChoices L} (H : WaveRecord w N)
    {y : Fin 3 × Pair → C(Icc 0 N.S, Graph (chartWeight w.η))}
    (hy : ∀ a, RealPath N.datum.geometry.labelled.toFramed N.datum.geometry.labelled.full
      (N.potentials a ∘ incl) (y a)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : N.datum.framed.leafSize 0 2 (N.datum.framed.hessians N.potentials) ≤
      ENNReal.ofReal C₀ * N.datum.framed.leafSize 0 2 (N.datum.framed.d N.datum.framed.pairs)) :
    ∑ a, H.wave.chart.cap ⟨0,le_rfl,N.length.1.le⟩ (y a ⟨0,le_rfl,N.length.1.le⟩) ≤
      18*((C₀+2)*L.CI)*ε := by
  have hi := N.initial_bound
  have hs := Record.chart_cap_sum H hy ⟨0,le_rfl,N.length.1.le⟩
  have hv : 0 ≤ L.CI*ε := mul_nonneg (zero_le_one.trans L.one_le_CI) N.scale.1.le
  exact (cap_arithmetic hC₀ hv hs h hi).trans_eq (by ring)

/-- The number `e_rem` for a pointwise bound of `E₀`, by integration of the square in time. -/
theorem Record.remainderNorm_le {C : ℝ} (h : ∀ z ∈ slab N.S, len N.remainder z ≤ C) :
    N.remainderNorm ≤ ENNReal.ofReal (√N.S*C) := by
  have ht : N.datum.framed.mixed ⊤ ⊤ N.remainder ≤ ENNReal.ofReal C :=
    mixed_top_of_leaf fun t ht => by
      rw [Fields.leafSize,eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact h (t,x) ⟨ht,mem_univ _⟩
  refine (mixed_two_le ⊤ N.remainder).trans ((mul_le_mul_right ht _).trans_eq ?_)
  exact (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

/-- **Lemma** `st:fd180-2:remainder`. The thresholds `d₂, δ₂` and the constant `C` depend only on
the low choices of the prefix. -/
theorem remainder_bounds (Q : PrefixChoices p) : ∃ d₂ δ₂ C : ℝ, 0 < d₂ ∧ 0 < δ₂ ∧ δ₂ ≤ 1 ∧ 1 ≤ C ∧
    ∀ {M d ε : ℝ} (N : Prefix.{u} Q M d ε), d ≤ d₂ → M*ε ≤ δ₂ → N.RemainderBounds C := by
  obtain ⟨d₁,δ₁,P,hd,hδ,hδ₁,-,-,-,-,hE⟩ := elliptic.{u} Q.low
  obtain ⟨m₀,C₀,hm₀,-,hC₀,hlow⟩ := low_potential P
  obtain ⟨-,-,hR⟩ := curl_remainder
  obtain ⟨m₁,C₁,hm₁,-,hC₁,hrem⟩ := hR P
  have hI : 0 ≤ Q.low.CI := zero_le_one.trans Q.low.one_le_CI
  have hc : 0 ≤ 18*((C₀+2)*Q.low.CI) := by positivity
  refine ⟨d₁,min δ₁ (min m₀ m₁),C₀+C₁+18*((C₀+2)*Q.low.CI),hd,lt_min hδ (lt_min hm₀ hm₁),
    (min_le_left _ _).trans hδ₁,by linarith,fun {M d ε} N hd' hm => ?_⟩
  have H : N.record.EllipticBounds P := hE N.record hd' (hm.trans (min_le_left _ _))
  have hm' := hm.trans (min_le_right _ _)
  have LP := hlow H.potentialData (hm'.trans (min_le_left _ _))
  have CR := hrem H.potentialData (hm'.trans (min_le_right _ _))
  obtain ⟨hU,hr⟩ := H.potentials_eq
  have hm₂ : 0 ≤ M*ε := H.potentialData.size.le
  have hε : 0 ≤ ε := N.record.scale.1.le
  have h₀ : ENNReal.ofReal (C₀*(M*ε)) ≤
      ENNReal.ofReal ((C₀+C₁+18*((C₀+2)*Q.low.CI))*(M*ε)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hm₂)
  have h₁ : C₁*(M*ε)^2 ≤ (C₀+C₁+18*((C₀+2)*Q.low.CI))*(M*ε)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hs (F : ℝ≥0∞ → ∀ {ι : Type} [Fintype ι], (ι → ChartPoint → ℝ) → ℝ≥0∞) :
      N.record.potentialNorms F ≤ H.potentialData.potentialSum F := by
    rw [PotentialData.potentialSum,hU]
    exact low_part _ _ _ _ _
  exact {
    mixed := (hs _).trans (LP.mixed.trans h₀)
    leaf := fun t ht => (hs _).trans ((LP.leaf t ht).trans h₀)
    wave := fun t ht => by
      have h := (split_le (split_le (LP.leaf t ht)).2).2
      rw [hU] at h
      exact h.trans h₀
    path := by
      choose y hy using H.potential_path (chartWeight Q.wave.η)
      have h := LP.spatial 0 ⟨le_rfl,N.record.length.1.le⟩
      rw [hU] at h
      exact ⟨y,hy,(N.optical.cap_zero_sum hy (zero_le_one.trans hC₀)
        (split_le (split_le h).1).2).trans (mul_le_mul_of_nonneg_right (by linarith) hε)⟩
    remainder := by
      have h := CR.mixed
      rw [hr] at h
      exact h.trans (ENNReal.ofReal_le_ofReal h₁)
    remainder_leaf := fun t ht => by
      have h := CR.leaf t ht
      rw [hr] at h
      exact h.trans (ENNReal.ofReal_le_ofReal h₁)
    pointwise := fun z hz => by
      have h := CR.pointwise z hz
      rw [hr] at h
      exact h.trans h₁
    norm := by
      have h (z : ChartPoint) (hz : z ∈ slab N.record.S) :
          len N.record.remainder z ≤ C₁*(M*ε)^2 := by
        have h := CR.pointwise z hz
        rwa [hr] at h
      refine (N.record.remainderNorm_le h).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← mul_assoc,mul_comm (√_)]
    bounded := CR.bounded }

end Curvature.NormalRecord
