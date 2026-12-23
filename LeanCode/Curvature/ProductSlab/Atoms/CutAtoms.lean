import Curvature.ProductSlab.Atoms.BilinearBand
import Curvature.ProductSlab.Atoms.Combinations
import Curvature.ProductSlab.Atoms.CoreBands
import Curvature.ProductSlab.Atoms.LinearBand
import Curvature.ProductSlab.Atoms.Weights

/-!
# Finite sums of cut core atoms

Proposition `st:improve2B:fixed:atoms`. A core atom is a finite sum of bands, and the decay in the
two band estimates is summed by the weights lemma. This gives the cost `b(h)` for the mixed norm
and `b(h)b(h')` for the null forms. A list with births and weights is a finite combination of atoms
with the coefficients `w_i1_{t ≥ s_i}`, which are at most `w_i`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Angular.Frequency (Sign)
open Impulse (SmoothPair spectralCore)
open Product (NullBound mixed_combination mixed_grad_congr)
open Wave (Point)
open Wave.Normal

/-- The constant `C_K`, the maximum of `8K^{10/7}G_{1/7}^{1/2}` and `16K⁴G_{1/4}`. -/
def atomConstant (K : ℝ) : ℝ :=
  max (8 * K ^ (10/7 : ℝ) * √(geometric (1/7))) (16 * K ^ 4 * geometric (1/4))

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X)

section Atom

variable {h h' : X} {f f' : Space → ℂ × ℂ} (hf : SmoothPair f) (he : D.spectral h =ᵐ[volume] f)
    (hf' : SmoothPair f') (he' : D.spectral h' =ᵐ[volume] f')
include hf he

/-- The band expansion of an atom as a combination with the coefficients one. -/
theorem atom_combination : ∃ E : Sign → Finset ℤ, EqOn (P.atom D.R f)
    (combination (Finset.univ.sigma E) (fun _ _ => 1)
      fun a => P.band D.ψ D.R a.1 (amplitude f a.1) a.2) (strip 0 S) := by
  obtain ⟨E,hE⟩ := P.atom_bands hf D.ψ D.R fun ε => (D.amplitude_norm he ε).1
  exact ⟨E,fun p hp => (hE p hp).trans (Finset.sum_congr rfl fun a _ => (one_smul ℝ _).symm)⟩

/-- The mixed norm of the first derivatives of one atom. -/
theorem atom_mixed : P.mixed 2 7 (P.grad (P.atom D.R f)) ≤
    ENNReal.ofReal (8 * K ^ (10/7 : ℝ) * √(geometric (1/7)) * D.budget h) := by
  have hw (ε : Sign) := (D.amplitude_norm he ε).1
  have hc : 0 ≤ 8 * K ^ (10/7 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans D.one_le) _)
  obtain ⟨E,hE⟩ := atom_combination D hf he
  have hs (a : (_ : Sign) × ℤ) :
      ContDiffOn ℝ ∞ (P.band D.ψ D.R a.1 (amplitude f a.1) a.2) (strip 0 S) :=
    (annular_bands D D.R a.1 a.2 (hw a.1)).1
  have hm := mixed_combination (P := P) (A := Finset.univ.sigma E) (c := fun _ _ => 1)
    (w := fun _ => 1) hs (fun _ _ _ => abs_one.le) (q := 2) (r := 7) one_le_two (by norm_num)
    (by norm_num)
  rw [mixed_grad_congr hE]
  refine hm.trans ?_
  rw [Finset.sum_sigma,ENNReal.ofReal_mul (mul_nonneg hc (Real.sqrt_nonneg _)),D.ofReal_budget,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ε _ => ?_
  have h₁ := (mass_weights D.ψ (hw ε) (hw ε) (E ε) ∅).1
  rw [(D.amplitude_norm he ε).2] at h₁
  rw [ENNReal.ofReal_mul hc,mul_assoc]
  refine le_trans (le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.mul_sum _ _ _).ge)
    (mul_le_mul_right h₁ _)
  rw [ENNReal.ofReal_one,one_mul,← mul_assoc,← ENNReal.ofReal_mul hc]
  refine (linear_band D D.R ε p (hw ε)).trans_eq ?_
  rw [show -|(p:ℝ)| / 14 = -(1/14 * |(p:ℝ)|) by ring]

include hf' he'

/-- The null forms of two atoms. -/
theorem atom_null (k l : Fin 3) : P.NullBound k l (P.atom D.R f) (P.atom D.R f')
    (ENNReal.ofReal (16 * K ^ 4 * geometric (1/4) * (D.budget h * D.budget h'))) := by
  have hw (ε : Sign) := (D.amplitude_norm he ε).1
  have hw' (ε : Sign) := (D.amplitude_norm he' ε).1
  have hK : 0 ≤ K := zero_le_one.trans D.one_le
  have hc : 0 ≤ 16 * K ^ 4 := by positivity
  have hG := geometric_nonneg (δ := 1/4) (by norm_num)
  obtain ⟨E,hE⟩ := atom_combination D hf he
  obtain ⟨E',hE'⟩ := atom_combination D hf' he'
  have hB := NullBound.sum (P := P) (A := Finset.univ.sigma E) (B := Finset.univ.sigma E')
    (c := fun _ _ => 1) (e := fun _ _ => 1) (w := fun _ => 1) (z := fun _ => 1) (k := k) (l := l)
    (C := fun a b => ENNReal.ofReal (16 * K ^ 4 * 2 ^ (-|(a.2:ℝ) - b.2| / 4)) *
      D.ψ.mass (amplitude f a.1) a.2 * D.ψ.mass (amplitude f' b.1) b.2)
    (fun a => (annular_bands D D.R a.1 a.2 (hw a.1)).1)
    (fun b => (annular_bands D D.R b.1 b.2 (hw' b.1)).1) (fun _ _ _ => abs_one.le)
    (fun _ _ _ => abs_one.le) fun a b => bilinear_band D D.R a.1 b.1 a.2 b.2 (hw a.1) (hw' b.1) k l
  refine (hB.mono ?_).congr hE.symm hE'.symm
  rw [ENNReal.ofReal_mul (mul_nonneg hc hG),ENNReal.ofReal_mul (apply_nonneg _ _),D.ofReal_budget,
    D.ofReal_budget,Finset.sum_mul_sum,Finset.mul_sum,Finset.sum_product,Finset.sum_sigma]
  refine Finset.sum_le_sum fun ε _ => ?_
  simp only [Finset.sum_sigma]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun ε' _ => ?_
  have h₁ := (mass_weights D.ψ (hw ε) (hw' ε') (E ε) (E' ε')).2
  rw [(D.amplitude_norm he ε).2,(D.amplitude_norm he' ε').2,mul_assoc] at h₁
  rw [ENNReal.ofReal_mul hc,mul_assoc,← Finset.sum_product']
  refine le_trans (le_trans (Finset.sum_le_sum fun z _ => ?_) (Finset.mul_sum _ _ _).ge)
    (mul_le_mul_right h₁ _)
  rw [mul_one,ENNReal.ofReal_one,one_mul,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hc,
    show -|(z.1:ℝ) - z.2| / 4 = -(1/4 * |((z.1 - z.2 : ℤ) : ℝ)|) by push_cast; ring]

end Atom

/-- A finite list of cut core atoms: core pairs `h_i`, births `s_i ∈ [0,S]` and weights
`w_i ≥ 0`. -/
structure CutAtoms (ι : Type*) where
  pair : ι → X
  core : ∀ i, pair i ∈ spectralCore D.spectral
  birth : ι → ℝ
  birth_mem : ∀ i, birth i ∈ Icc 0 S
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i

namespace CutAtoms

variable {D} {ι ι' : Type*} (U : CutAtoms D ι) (U' : CutAtoms D ι')

/-- The smooth representative of a pair of the list. -/
def rep (i : ι) : Space → ℂ × ℂ := (U.core i).choose

theorem rep_smooth (i : ι) : SmoothPair (U.rep i) := (U.core i).choose_spec.1

theorem rep_ae (i : ι) : D.spectral (U.pair i) =ᵐ[volume] U.rep i := (U.core i).choose_spec.2

/-- The coefficient `w_i1_{t ≥ s_i}`. -/
def coefficient (i : ι) (t : ℝ) : ℝ := if U.birth i ≤ t then U.weight i else 0

theorem coefficient_le (i : ι) (t : ℝ) : |U.coefficient i t| ≤ U.weight i := by
  unfold coefficient
  split_ifs
  · exact (abs_of_nonneg (U.weight_nonneg i)).le
  · exact abs_zero.trans_le (U.weight_nonneg i)

variable [Fintype ι] [Fintype ι']

/-- The field `U = Σ_i w_i1_{t ≥ s_i}Ph_i`. -/
def field : Point 3 → ℂ :=
  combination Finset.univ U.coefficient fun i => P.atom D.R (U.rep i)

/-- The cost `p_U = Σ_i w_ib(h_i)`. -/
def cost : ℝ := ∑ i, U.weight i * D.budget (U.pair i)

theorem cost_nonneg : 0 ≤ U.cost :=
  Finset.sum_nonneg fun i _ => mul_nonneg (U.weight_nonneg i) (apply_nonneg _ _)

/-- The field does not depend on the representatives of the pairs. -/
theorem field_eq {f : ι → Space → ℂ × ℂ} (hf : ∀ i, D.spectral (U.pair i) =ᵐ[volume] f i)
    (p : Point 3) : U.field p =
      ∑ i, if U.birth i ≤ p.1 then (U.weight i : ℂ) * P.atom D.R (f i) p else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : P.atom D.R (U.rep i) p = P.atom D.R (f i) p := congrArg (fun v => D.R.map (v p))
    (Impulse.halfWave_congr ((U.rep_ae i).symm.trans (hf i)) P.u)
  change U.coefficient i p.1 • P.atom D.R (U.rep i) p = _
  rw [h,coefficient]
  split_ifs
  · exact Complex.real_smul
  · exact zero_smul ℝ _

/-- On each leaf of the slab, also at the births, the derivatives act on the atoms only. -/
theorem deriv_field {p : Point 3} (hp : p ∈ strip 0 S) (i j : Fin 3) :
    P.d i U.field p = combination Finset.univ U.coefficient
        (fun a => P.d i (P.atom D.R (U.rep a))) p ∧
      P.d i (P.d j U.field) p = combination Finset.univ U.coefficient
        (fun a => P.d i (P.d j (P.atom D.R (U.rep a)))) p :=
  ⟨Product.d_combination (fun a => P.atom_smooth (U.rep_smooth a) D.R) hp i,
    Product.d₂_combination (fun a => P.atom_smooth (U.rep_smooth a) D.R) hp i j⟩

end CutAtoms

/-- **Proposition** `st:improve2B:fixed:atoms`. For finite lists of cut core atoms
`‖dU‖_{L²_tL⁷} ≤ C_Kp_U`, and the null forms `Q_{ij}(e_kU,e_lU')` are bounded in the gradient dual
of almost every leaf by a function with norm at most `C_Kp_Up_{U'}` in `L²(dt)`. The constant
depends on K only, and one function serves all i, j. -/
theorem cut_atoms {ι ι' : Type*} [Fintype ι] [Fintype ι'] (U : CutAtoms D ι)
    (U' : CutAtoms D ι') :
    P.mixed 2 7 (P.grad U.field) ≤ ENNReal.ofReal (atomConstant K * U.cost) ∧
    ∀ k l : Fin 3, P.NullBound k l U.field U'.field
      (ENNReal.ofReal (atomConstant K * (U.cost * U'.cost))) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one_le
  have hG := geometric_nonneg (δ := 1/4) (by norm_num)
  have h₁ : 0 ≤ 8 * K ^ (10/7 : ℝ) * √(geometric (1/7)) := by positivity
  have h₂ : 0 ≤ 16 * K ^ 4 * geometric (1/4) := by positivity
  constructor
  · refine (mixed_combination (fun i => P.atom_smooth (U.rep_smooth i) D.R)
      (fun i _ => U.coefficient_le i) one_le_two (by norm_num) (by norm_num)).trans ?_
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) U.cost_nonneg))
    rw [CutAtoms.cost,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg h₁ (mul_nonneg (U.weight_nonneg i) (apply_nonneg _ _))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm,ENNReal.ofReal_mul (U.weight_nonneg i)]
    exact mul_le_mul_right (atom_mixed D (U.rep_smooth i) (U.rep_ae i)) _
  · intro k l
    refine (NullBound.sum (fun i => P.atom_smooth (U.rep_smooth i) D.R)
      (fun j => P.atom_smooth (U'.rep_smooth j) D.R) (fun i _ => U.coefficient_le i)
      (fun j _ => U'.coefficient_le j) fun i j => atom_null D (U.rep_smooth i) (U.rep_ae i)
        (U'.rep_smooth j) (U'.rep_ae j) k l).mono ?_
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (mul_nonneg U.cost_nonneg U'.cost_nonneg)))
    rw [CutAtoms.cost,CutAtoms.cost,Finset.sum_mul_sum,← Finset.sum_product',Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg h₂ (mul_nonneg (mul_nonneg
        (U.weight_nonneg _) (apply_nonneg _ _)) (mul_nonneg (U'.weight_nonneg _)
          (apply_nonneg _ _)))]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (U.weight_nonneg _) (U'.weight_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Curvature.ProductSlab.FixedPhase
