import Curvature.Green.Capacity.Sobolev.Derivative
import Curvature.Green.Capacity.Sobolev.Piece

/-!
# Homogeneous Sobolev inequality from a fixed family of ends

Proposition `sc:green:AE-Sobolev`. The chosen chain and partition
are arbitrary, subject to the geometric conditions. The constant
uses the actual derivative suprema and the prescribed chain cost.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Sobolev (S₃ S₃_pos)
open Hilbert.ManifoldEnergy (tests smooth SobolevBound)
open Capacity
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ : ℝ} {A : AEEnds hg N R₀ Λ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Capacity.Partition

variable (P : Partition A ι) (W : Chain g κ)

def coefficient (i : ι ⊕ Fin N) := (P.scale i)^(3/2:ℝ) * (1 + P.D i)

def localCost (A : AEEnds hg N R₀ Λ) (W : Chain g κ) :=
  coreCost R₀ Λ (W.cost hg) ((volumeMeasure hg).real A.core)

def constant : ℝ := S₃ * (1 + localCost A W) * ∑ i, P.coefficient i

theorem coefficient_pos (i) : 0 < P.coefficient i :=
  mul_pos (Real.rpow_pos_of_pos (P.comparison i).positive _)
    (add_pos_of_pos_of_nonneg one_pos (P.D_nonneg i))

theorem localCost_nonneg (A : AEEnds hg N R₀ Λ) (W : Chain g κ) : 0 ≤ localCost A W :=
  coreCost_nonneg A.radius A.one (W.cost_nonneg hg) _

theorem constant_pos : 0 < P.constant W :=
  mul_pos (mul_pos S₃_pos (add_pos_of_pos_of_nonneg one_pos (localCost_nonneg A W)))
    (Finset.sum_pos (fun i _ => P.coefficient_pos i)
      ⟨.inr A.distinguished,Finset.mem_univ _⟩)

private theorem cost_comparison {B c d : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {x y : ℝ≥0∞} (hy : y ≤ ENNReal.ofReal c * x) :
    ENNReal.ofReal (B * S₃) * (x + ENNReal.ofReal d * y) ≤
      ENNReal.ofReal (S₃ * (1 + c) * (B * (1+d))) * x := by
  have hs := S₃_pos
  refine le_trans (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hy _)) _) ?_
  have h : B*S₃ * (1+d*c) ≤ S₃ * (1+c) * (B*(1+d)) := by
    refine le_trans (b := B*S₃ * ((1+c)*(1+d))) (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hb hs.le)) (le_of_eq (by ring))
    nlinarith
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) x)
  rw [ENNReal.ofReal_mul (mul_nonneg hb hs.le),ENNReal.ofReal_add zero_le_one
    (mul_nonneg hd hc),ENNReal.ofReal_one,ENNReal.ofReal_mul hd,mul_assoc,add_mul,one_mul,
    mul_assoc]

theorem piece (hs : A.core ∪ closure A.band ⊆ W.region) (u : tests M) (i : ι ⊕ Fin N) :
    eLpNorm (P.ρ i * u.val) 6 (volumeMeasure hg) ≤
      ENNReal.ofReal (S₃ * (1 + localCost A W) * P.coefficient i) *
        eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg) := by
  have hh : HasCompactSupport (P.ρ i * u.val) := (Hilbert.ManifoldEnergy.compact u).mul_left
  have h₀ : ContMDiff I 𝓘(ℝ,ℝ) ∞ (P.ρ i * u.val) := (P.regular i).mul (smooth u)
  have hc := (P.comparison i).mono (show tsupport (P.ρ i * u.val) ⊆ tsupport (P.ρ i)
    from tsupport_mul_subset_left)
  exact (piece_sobolev hg (P.atlas i) h₀ hh hc).trans
    ((mul_le_mul_right (P.product i u) _).trans (cost_comparison
      (Real.rpow_nonneg hc.positive.le _) (localCost_nonneg A W) (P.D_nonneg i)
      (A.core_capacity u W A.core_compact hs)))

theorem estimate (hs : A.core ∪ closure A.band ⊆ W.region) (u : tests M) :
    eLpNorm u.val 6 (volumeMeasure hg) ≤ ENNReal.ofReal (P.constant W) *
      eLpNorm (hg.differentialNorm u.val) 2 (volumeMeasure hg) := by
  have he : u.val = ∑ i, P.ρ i * u.val := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,← Finset.sum_mul,P.sum,one_mul]
  conv_lhs => rw [he]
  refine (eLpNorm_sum_le (fun i _ =>
    ((P.regular i).continuous.mul (smooth u).continuous).aestronglyMeasurable)
      (by norm_num : (1:ℝ≥0∞) ≤ 6)).trans ?_
  rw [constant,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg,Finset.sum_mul]
  · exact Finset.sum_le_sum fun i _ => P.piece W hs u i
  · exact fun i _ => mul_nonneg (mul_nonneg S₃_pos.le
      (add_nonneg zero_le_one (localCost_nonneg A W))) (P.coefficient_pos i).le

theorem sobolev (hs : A.core ∪ closure A.band ⊆ W.region) :
    SobolevBound hg (P.constant W) := by
  refine ⟨(P.constant_pos W).le,fun t => ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (LapseEnergy.test_mem hg t).2.ne) (P.estimate W hs t)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (P.constant_pos W).le,
    ← funext (Acceleration.length_eq hg t.val)] at h
  exact h

end Capacity.Partition

namespace AEEnds

theorem sobolev (A : AEEnds hg N R₀ Λ) :
    ∃ S : ℝ, 0 < S ∧ SobolevBound hg S := by
  obtain ⟨s,⟨P⟩⟩ := A.partition
  obtain ⟨t,W,hs⟩ := A.chain_for A.core_compact
  exact ⟨P.constant W,P.constant_pos W,P.sobolev W hs⟩

end AEEnds
end Curvature.Green
