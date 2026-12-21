import Curvature.Initial.ScalarAssembly.Phase
import Curvature.Initial.ScalarAssembly.Frequency

/-!
# Partitions and cap pairs

Definition 63.3, `st:scalar-assembly:setting` (N5),(N6).
The weights sum to one on the entire sphere. Each width has its
own finite separated set. There is no measurability condition in
the width and no disjointness requirement on the weights.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D)
open Differentiate (unit)

structure Partition {ι : Type*} [Fintype ι] (ν : ι → Sphere) (r : ℝ) where
  weight : ι → Sphere → ℝ
  borel : ∀ i, Measurable (weight i)
  nonneg : ∀ i w, 0 ≤ weight i w
  unity : ∀ w, ∑ i, weight i w = 1
  support : ∀ i, tsupport (weight i) ⊆ cap (ν i) r

namespace Partition
variable {ι : Type*} [Fintype ι] {ν : ι → Sphere} {r : ℝ} (P : Partition ν r)

theorem range (i : ι) (w : Sphere) : P.weight i w ∈ Icc 0 1 :=
  ⟨P.nonneg _ _,(Finset.single_le_sum (f := fun j => P.weight j w)
    (fun j _ => P.nonneg j w) (Finset.mem_univ i)).trans_eq (P.unity w)⟩

def cut (i : ι) := (angular_mask (P.borel i) (P.range i)).op

theorem cut_ae (i : ι) (f : D) : ⇑(P.cut i f).val =ᵐ[volume]
    fun ξ => angular (P.weight i) ξ • f.val ξ :=
  (angular_mask (P.borel i) (P.range i)).op_ae f

theorem sum_cut (f : D) : ∑ i, P.cut i f = f := by
  apply Subtype.ext
  apply Lp.ext
  rw [Submodule.coe_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => P.cut_ae i f),Measure.ae_ne volume (0:Space)]
    with ξ he hz
  simp only [he,angular,if_neg hz,← Finset.sum_smul,P.unity,one_smul]

theorem cut_band {Λ B : ℝ} {f : D} (hf : f ∈ band Λ B) (i : ι) :
    P.cut i f ∈ band Λ B :=
  (angular_mask (P.borel i) (P.range i)).preserves hf

end Partition

abbrev Width := Ioc (0:ℝ) 1

structure Fine (C : ℝ) (h : Width) where
  Z : Finset Sphere
  separated : ∀ i j : Z, i ≠ j → h.val ≤ dist i.val j.val
  eta : Partition (fun i : Z => i.val) (C * h.val)

structure Partitions where
  τ : ℝ
  ρ : ℝ
  C : ℝ
  threshold : τ ∈ Ioc 0 1
  radius : ρ ∈ Ioc 0 (τ/16)
  constant : 1 ≤ C
  N : ℕ
  positive : 1 ≤ N
  center : Fin N → Sphere
  alpha : Partition center ρ
  fine : ∀ h : Width, Fine C h

def width {Λ : ℝ} (hΛ : 1 ≤ Λ) : Width :=
  ⟨Λ^(-(1/2:ℝ)),Real.rpow_pos_of_pos (zero_lt_one.trans_le hΛ) _,
    Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num)⟩

namespace Partitions
variable (P : Partitions) (h : Width)

abbrev Label := Fin P.N × ↥(P.fine h).Z

def opposite (s t : Fin P.N) : Prop :=
  ⟪(P.center s).val,(P.center t).val⟫ < -1 + P.τ

def coarse (s : Fin P.N) := P.alpha.cut s

def weight (a : P.Label h) (w : Sphere) :=
  P.alpha.weight a.1 w * (P.fine h).eta.weight a.2 w

def piece (a : P.Label h) : D →ₗ[ℂ] D :=
  ((P.fine h).eta.cut a.2).comp (P.coarse a.1)

theorem piece_ae (a : P.Label h) (f : D) :
    ⇑(P.piece h a f).val =ᵐ[volume] fun ξ => angular (P.weight h a) ξ • f.val ξ := by
  refine ((P.fine h).eta.cut_ae a.2 (P.coarse a.1 f)).trans ?_
  filter_upwards [P.alpha.cut_ae a.1 f] with ξ he
  by_cases hz : ξ = 0
  · simp [angular,hz]
  simp only [coarse,he,angular,if_neg hz,weight,smul_smul,mul_comm]

theorem sum_fine (s : Fin P.N) (f : D) :
    ∑ ν : (P.fine h).Z, P.piece h (s,ν) f = P.coarse s f :=
  (P.fine h).eta.sum_cut (P.coarse s f)

theorem sum_piece (f : D) : ∑ a : P.Label h, P.piece h a f = f := by
  rw [Fintype.sum_prod_type]
  simp_rw [P.sum_fine]
  exact P.alpha.sum_cut f

theorem piece_band {Λ B : ℝ} {f : D} (hf : f ∈ band Λ B) (a : P.Label h) :
    P.piece h a f ∈ band Λ B :=
  (P.fine h).eta.cut_band (P.alpha.cut_band hf a.1) a.2

def separation (a a' : P.Label h) := dist a.2.val a'.2.val

def valid (L : ℕ) : Prop := 2 * P.C ≤ (L:ℝ)

def near (L : ℕ) (a a' : P.Label h) : Prop := P.separation h a a' ≤ L * h.val

def far (L : ℕ) (a a' : P.Label h) : Prop :=
  L * h.val < P.separation h a a' ∧ ¬ P.opposite a.1 a'.1

def neighborCount (L : ℕ) := P.N * (2 * L + 1)^2

def cutoff (L : ℕ) := 16 * ((L:ℝ) + 2 * P.C)^2

end Partitions
end Curvature.Initial.ScalarAssembly
