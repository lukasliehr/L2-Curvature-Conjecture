import Curvature.Graph.Ambient.Product
import Curvature.Graph.Ambient.Interpolation

/-!
# Point evaluation of the complete ordered jet

Apply the order-n integer norm comparison to the localized field.
The direction list splits after the first j − 2 letters, leaving
exactly two derivatives on the original smooth field.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

open Sobolev (indices mem_indices)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

variable [FiniteDimensional ℝ V]

def highCost (a : ℝ) (n : ℕ) :=
  Real.sqrt (((4:ℝ)+1)^n * ∑ α ∈ indices 4 n, partialCost a α ^ 2)

theorem integer_norm (v : 𝓢(F,V)) (hk : HasCompactSupport v)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ α ∈ indices 4 n, (eLpNorm (directional (coordinateDirections α) v) 2 volume).toReal ≤
       partialCost a α * B) :
    ‖Hs.ofRealSchwartz n v‖ ≤ highCost a n * B := by
  let D (α : MultiIndex 4) := directional (coordinateDirections α) v
  have hd : ContDiff ℝ ∞ v := v.smooth ⊤
  have hm (α : MultiIndex 4) : MemLp (D α) 2 volume :=
    (Sobolev.directional_contDiff hd _).continuous.memLp_of_hasCompactSupport
      (Sobolev.compact_directional hd hk _)
  let G (α : MultiIndex 4) := (hm α).toLp (D α)
  have hc : ContDiffOn ℝ n v (⊤ : TopologicalSpace.Opens F) := (v.smooth n).contDiffOn
  have hw (α : MultiIndex 4) (hα : α ∈ indices 4 n) :
      Sobolev.HasWeakPartial ⊤ α (Hs.realPhysical (Nat.cast_nonneg n) (Hs.ofRealSchwartz n v))
        (G α) := by
    rw [Hs.realPhysical_ofSchwartz]
    exact Sobolev.HasWeakDeriv.congr (Sobolev.classical_weak hc α (mem_indices.mp hα)).1
      (ae_restrict_of_ae (v.coeFn_toLp 2 volume).symm)
      (ae_restrict_of_ae (hm α).coeFn_toLp.symm)
  have hp : 0 ≤ highCost a n := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hp hb)
  refine (Hs.real_integer_norm_bounds (g := G) hw).2.trans ?_
  rw [highCost,mul_pow,Real.sq_sqrt (by positivity),mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α hα => ?_) (by positivity)
  rw [← mul_pow,show G α = (hm α).toLp _ from rfl,Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (h α hα) 2

def singleCost (a : ℝ) (n : ℕ) := evalCost * max 3 (highCost a n)

theorem singleCost_nonneg (a : ℝ) (n : ℕ) : 0 ≤ singleCost a n :=
  mul_nonneg evalCost_nonneg (le_trans (by norm_num) (le_max_left 3 _))

theorem single (ha : 0 < a) (hj : 2 ≤ j) (hβ : β ∈ Ico (0:ℝ) 1)
    (hn : ((j-2+3:ℕ):ℝ)/(1-β) < n) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    {x : X} (hfin : mass a n Q x < ⊤) {z : F}
    (hc : cutoff a x =ᶠ[𝓝 z] 1) (w : Word j) :
    weight x ^ β * ‖jet j Q z w‖ ≤ singleCost a n * Real.sqrt (mass a n Q x).toReal := by
  let u := (List.ofFn w).take (j-2)
  let l := (List.ofFn w).drop (j-2)
  have hu : u.length = j-2 := by simp [u,List.length_take]
  have hl : l.length = 2 := by simp only [l,List.length_drop,List.length_ofFn]; omega
  let v : 𝓢(F,V) := (localized_compact a x l Q).toSchwartzMap (localized_smooth ha hQ x l)
  have hv : ⇑v =ᶠ[𝓝 z] directional (l.map axis) Q := by
    filter_upwards [hc] with y hy
    change cutoff a x y • directional (l.map axis) Q y = _
    rw [hy,Pi.one_apply,one_smul]
  have he : jet j Q z w = directional (u.map axis) v z := by
    rw [(Sobolev.directional_congr hv (u.map axis)).eq_of_nhds,← append,← List.map_append,
      show u ++ l = List.ofFn w from List.take_append_drop _ _]
    rfl
  have hi := integer_norm v (localized_compact a x l Q) (Real.sqrt_nonneg (mass a n Q x).toReal)
    (n := n) (a := a) (fun α hα => partial_size ha hl hQ hfin α (mem_indices.mp hα))
  have hs : ((u.length+3 : ℕ):ℝ)/(1-β) < n := by rwa [hu]
  rw [he,singleCost,mul_assoc]
  refine weighted_prefix v u z hβ hs (weight_ge_one x)
    ((weighted_low ha hl hfin).trans ?_) (hi.trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

def orderedCost (a : ℝ) (j n : ℕ) :=
  Real.sqrt (Fintype.card (Word j)) * singleCost a n

theorem orderedCost_nonneg (a : ℝ) (j n : ℕ) : 0 ≤ orderedCost a j n :=
  mul_nonneg (Real.sqrt_nonneg _) (singleCost_nonneg a n)

theorem ordered (ha : 0 < a) (hj : 2 ≤ j) (hβ : β ∈ Ico (0:ℝ) 1)
    (hn : ((j-2+3:ℕ):ℝ)/(1-β) < n) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    {x : X} (hfin : mass a n Q x < ⊤) {z : F} (hc : cutoff a x =ᶠ[𝓝 z] 1) :
    weight x ^ β * ‖jet j Q z‖ ≤ orderedCost a j n * Real.sqrt (mass a n Q x).toReal := by
  apply le_of_sq_le_sq _ (mul_nonneg (orderedCost_nonneg _ _ _) (Real.sqrt_nonneg _))
  rw [orderedCost,mul_assoc,mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _),
    PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  have h := weight_pos x
  refine (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => (singleCost a n * Real.sqrt (mass a n Q x).toReal)^2)
    fun w _ => ?_).trans_eq ?_
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (single ha hj hβ hn hQ hfin hc w) 2
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Curvature.Graph.Ambient
