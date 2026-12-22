import Curvature.Initial.HorizontalCalculus.Basic
import Curvature.Sharp.Fractional
import Curvature.Sharp.Setting
import Curvature.Initial.BranchEnergy.Classical

/-!
# Smooth coefficients on the half-order interval

In (P3)(iv), start with the endpoint given by the planar
fractional theorem. Interpolate with multiplication on L² and
take the bilinear transpose for the negative orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


abbrev Scalar := Plane → ℂ

structure Mult (m : Scalar) (b K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  available : Nonempty (Action m b K)

namespace Mult
variable {m n : Scalar} {K L b : ℝ}

def act (h : Mult m b K) : Action m b K := Classical.choice h.available

theorem nonneg (h : Mult m b K) : 0 ≤ K := (norm_nonneg _).trans h.act.bound

theorem enlarge (h : Mult m b K) (hk : K ≤ L) : Mult m b L :=
  ⟨h.smooth,h.act.enlarge hk⟩

theorem one (b : ℝ) : Mult (fun _ => 1) b 1 := by
  refine ⟨contDiff_const,⟨ContinuousLinearMap.id ℂ _,ContinuousLinearMap.norm_id_le,?_⟩⟩
  intro f u _ hu
  simpa only [Pi.mul_def,one_mul] using! hu

theorem zero (b : ℝ) : Mult (fun _ => 0) b 0 := by
  refine ⟨contDiff_const,⟨0,(norm_zero).le,?_⟩⟩
  intro f u _ _
  have he := PlanarMultipliers.core_rep b (0:CompactTest)
  simpa only [map_zero,Pi.mul_def,zero_mul,zero_apply] using! he

theorem mul (h : Mult m b K) (k : Mult n b L) : Mult (m*n) b (K*L) := by
  refine ⟨h.smooth.mul k.smooth,⟨h.act.op.comp k.act.op,
    (h.act.op.opNorm_comp_le k.act.op).trans (mul_le_mul h.act.bound k.act.bound
      (norm_nonneg _) h.nonneg),?_⟩⟩
  intro f u _ hu
  rw [mul_assoc]
  exact h.act.smooth h.smooth (k.act.smooth k.smooth hu)

theorem add (h : Mult m b K) (k : Mult n b L) : Mult (m+n) b (K+L) := by
  refine ⟨h.smooth.add k.smooth,⟨h.act.op + k.act.op,
    (norm_add_le ..).trans (add_le_add h.act.bound k.act.bound),?_⟩⟩
  intro f u hf hu
  rw [add_mul]
  exact BranchEnergy.rep_add (h.act.l2 hf hu) (k.act.l2 hf hu)

theorem sum {ι : Type*} (s : Finset ι) {m : ι → Scalar} {k : ι → ℝ}
    (h : ∀ i, Mult (m i) b (k i)) :
    Mult (fun y => ∑ i ∈ s, m i y) b (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero b
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type*} (s : Finset ι) {m : ι → Scalar} (h : ∀ i, Mult (m i) b K) :
    Mult (fun y => ∏ i ∈ s, m i y) b (K^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.card_empty,pow_zero]; exact one b
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact (h i).mul ih

theorem of_coeff {m : Plane → ℝ} (h : Coeff m K) (hb : |b| ≤ 3/2) :
    Mult (IncomingMultipliers.embed m) b K :=
  ⟨Complex.ofRealCLM.contDiff.comp h.1,h.2 b hb⟩

end Mult

def fractionalCost := max 1 (Sharp.Fractional.cost (1/2))

theorem fractional_one : 1 ≤ fractionalCost := le_max_left ..

theorem fractional {m : Scalar} {b : ℝ} (hm : ContDiff ℝ ∞ m)
    (hu : MemLp m ⊤ volume) (hd : MemLp (classicalGradient m) 2 volume)
    (hb : |b| ≤ 1/2) :
    Mult m b (fractionalCost * (lpNorm m ⊤ volume + lpNorm (classicalGradient m) 2 volume)) := by
  have hw : Sobolev.HasWeakGradient ⊤ m (classicalGradient m) :=
    ⟨hm.continuous.locallyIntegrable.locallyIntegrableOn _,fun i =>
      Sobolev.hasWeakDeriv_of_contDiffOn (hm.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).contDiffOn (axis i)⟩
  have hK : 0 ≤ lpNorm m ⊤ volume + lpNorm (classicalGradient m) 2 volume :=
    add_nonneg lpNorm_nonneg lpNorm_nonneg
  have h₀ := (le_add_of_nonneg_right (show 0 ≤ lpNorm (classicalGradient m) 2 volume
    from lpNorm_nonneg)).trans (le_mul_of_one_le_left hK fractional_one)
  have he : Nonempty (Action m (1/2)
      (fractionalCost * (lpNorm m ⊤ volume + lpNorm (classicalGradient m) 2 volume))) := by
    refine PlanarMultipliers.extend hu (by norm_num) (lpNorm_nonneg.trans h₀) ?_
    intro φ
    obtain ⟨v,hv,hn⟩ := Sharp.multiplier_Hs Heat.Bands.Cutoff.standard
      Sharp.PlaneSobolev.half_range hu hd hw (testMap (1/2) φ)
    refine ⟨v,PlanarMultipliers.represents (by norm_num) ?_,?_⟩
    · filter_upwards [hv,PlanarMultipliers.physical (by norm_num)
        (PlanarMultipliers.core_rep (1/2) φ)] with y hy hz
      exact hy.trans (congrArg (m y * ·) hz)
    rw [toReal_eLpNorm hu.1,toReal_eLpNorm hd.1] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hK) (norm_nonneg _))
  exact ⟨hm,he.elim fun A => PlanarMultipliers.range hu (by norm_num) h₀ A hb⟩

end Curvature.Initial.HorizontalCalculus
