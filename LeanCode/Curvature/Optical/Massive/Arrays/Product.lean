import Curvature.Optical.Massive.Arrays.Column

/-!
# Bilinear products of fixed lists

Expand both arguments in fixed orthonormal bases. For every scalar
product insert the single vector given by the bilinear map on those
two basis vectors. Empty index sets and zero maps satisfy the same
estimate by finite summation.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply)
open Initial.ForcedStrip (Norms.Represents)
open Optical.CutTrace (size)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {a b d B C : ℝ}

set_option maxHeartbeats 600000

open Sharp.ProductEnvelope (cost cost_pos real_product)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem bilinear_expansion (e : OrthonormalBasis ι ℝ V) (w : OrthonormalBasis κ ℝ W)
    (β : V →L[ℝ] W →L[ℝ] E) (x : V) (y : W) :
    β x y = ∑ i, ∑ j, (e.repr x i * w.repr y j) • β (e i) (w j) := by
  conv_lhs => rw [← e.sum_repr x,← w.sum_repr y]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem column_bound (e : OrthonormalBasis ι ℝ V) (w : OrthonormalBasis κ ℝ W)
    (β : V →L[ℝ] W →L[ℝ] E) (i : ι) (j : κ) :
    ‖β (e i) (w j)‖ ≤ ‖β‖ := by
  have he := (β (e i)).le_opNorm (w j)
  rw [w.norm_eq_one,mul_one] at he
  exact he.trans (by simpa using β.le_opNorm (e i))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem sum_products (e : OrthonormalBasis ι ℝ V) (w : OrthonormalBasis κ ℝ W)
    (β : V →L[ℝ] W →L[ℝ] E) {u : X → V} {v : X → W} (hd : 0 ≤ d)
    (h : ∀ i j, Bound d (fun x => e.repr (u x) i * w.repr (v x) j) B) (hB : 0 ≤ B) :
    Bound d (fun x => β (u x) (v x)) (Fintype.card ι * (Fintype.card κ * (‖β‖ * B))) := by
  have hh (i : ι) (j : κ) := ((h i j).column (β (e i) (w j))).mono
    (mul_le_mul_of_nonneg_right (column_bound e w β i j) hB)
  have he := Bound.sum hd fun i => Bound.sum hd (hh i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.congr (Eventually.of_forall fun x => (bilinear_expansion e w β (u x) (v x)).symm)

theorem scalar_product (C₀ : Cutoff) (ha : a ∈ Icc (1/2:ℝ) 1) (hd : d = a/2)
    {u v : X → ℝ} (hu : Bound a u B) (hv : Bound 1 v C) :
    Bound d (fun x => u x * v x) (cost * B * C) := by
  have hB := hu.nonneg
  obtain ⟨_,u',hu',eu⟩ := hu
  obtain ⟨_,v',hv',ev⟩ := hv
  obtain ⟨g,hg,hb⟩ := real_product C₀ ha (right_mem_Icc.mpr (by norm_num))
    (r := d) (by linarith) u' v'
  refine ⟨by linarith [ha.1],g,hb.trans ?_,hg.trans (eu.mul ev)⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu' cost_pos.le) hv'
    (norm_nonneg _) (mul_nonneg cost_pos.le hB)

theorem product (C₀ : Cutoff) (ha : a ∈ Icc (1/2:ℝ) 1) (hd : d = a/2)
    (β : V →L[ℝ] W →L[ℝ] E) {u : X → V} {v : X → W}
    (hu : Bound a u B) (hv : Bound 1 v C) :
    Bound d (fun x => β (u x) (v x))
      ((finrank ℝ V * finrank ℝ W * cost) * ‖β‖ * B * C) := by
  let e := stdOrthonormalBasis ℝ V
  let w := stdOrthonormalBasis ℝ W
  have h := sum_products e w β (d := d) (u := u) (v := v) (by linarith [ha.1])
    (fun i j => scalar_product C₀ ha hd (hu.scalar e i) (hv.scalar w j))
    (mul_nonneg (mul_nonneg cost_pos.le hu.nonneg) hv.nonneg)
  exact h.mono (by rw [Fintype.card_fin,Fintype.card_fin]; exact le_of_eq (by ring))

end Curvature.Optical.Massive.Arrays
