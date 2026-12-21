import Curvature.Weighted.Anchored.Product
import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Weighted.Identification

/-!
# The gradient of the divergence in the central-weight space

For fixed component i the three multi-indices eᵢ + eⱼ are distinct.
The square sum over j is therefore bounded by the full scalar A norm
squared, without passing through the ordered Hessian. Taking the sum
of the three component contributions costs only √3.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis HasWeakDeriv HasWeakPartial)
open Mixed (unitIndex)

def read (i : Fin 3) : Column →ₗ[ℝ] Scalar where
  toFun u := (vec_mem.mp (Hs.mem u) i).toHs ℝ
  map_add' u v := by
    apply Hs.ext
    refine ((vec_mem.mp (Hs.mem (u+v)) i).repr_toHs ℝ).trans ?_
    refine EventuallyEq.trans ?_ (Hs.repr_add _ _).symm
    filter_upwards [Hs.repr_add u v,(vec_mem.mp (Hs.mem u) i).repr_toHs ℝ,
      (vec_mem.mp (Hs.mem v) i).repr_toHs ℝ] with x he hu hv
    rw [Pi.add_apply,hu,hv,he,Pi.add_apply]
    rfl
  map_smul' c u := by
    apply Hs.ext
    refine ((vec_mem.mp (Hs.mem (c • u)) i).repr_toHs ℝ).trans ?_
    refine EventuallyEq.trans ?_ (Hs.repr_smul c _).symm
    filter_upwards [Hs.repr_smul c u,(vec_mem.mp (Hs.mem u) i).repr_toHs ℝ] with x he hu
    rw [Pi.smul_apply,hu,he,Pi.smul_apply]
    rfl

theorem read_ae (i : Fin 3) (u : Column) :
    Hs.repr (read i u) =ᵐ[vol ⊤] fun x => Hs.repr u x i :=
  (vec_mem.mp (Hs.mem u) i).repr_toHs ℝ

theorem read_norm (i : Fin 3) (u : Column) :
    ‖read i u‖ = size (fun x => Hs.repr u x i) :=
  (vec_mem.mp (Hs.mem u) i).norm_toHs ℝ

theorem read_sq (u : Column) : ∑ i, ‖read i u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [read_norm]
  rw [← vec_sq (Hs.mem u),Hs.norm_eq u]
  rfl

def secondIndex (i : Fin 3) : Fin 3 ↪ JetIndex 2 where
  toFun j := ⟨unitIndex i + unitIndex j,mem_indices.mpr (by simp)⟩
  inj' := by
    intro j k hj
    have hh : unitIndex i + unitIndex j = unitIndex i + unitIndex k :=
      congrArg Subtype.val hj
    have he := congrFun (add_left_cancel hh) j
    by_contra hn
    simp [unitIndex,hn] at he

theorem second_factor (i j : Fin 3) (x : X) :
    factor (-5/2) 0 x = factor (-1/2) (secondIndex i j).val x := by
  change _ = factor _ (unitIndex i + unitIndex j) x
  norm_num [factor,exponent]

theorem second_mem (i j : Fin 3) (f : Scalar) :
    MemL2Weight ⊤ (-5/2) (derivative ⊤ (secondIndex i j).val (Hs.repr f)) := by
  apply memL2Weight_iff.mpr
  simp only [second_factor i j]
  exact (Hs.mem f).partial_mem (secondIndex i j)

def second (i j : Fin 3) : Scalar →ₗ[ℝ] Source where
  toFun f := (second_mem i j f).toHs ℝ
  map_add' f g := by
    apply Hs.ext
    refine ((second_mem i j (f+g)).repr_toHs ℝ).trans ?_
    refine EventuallyEq.trans ?_ (Hs.repr_add _ _).symm
    have hh (u : Scalar) := (Hs.localSobolev u).weak (secondIndex i j)
    exact (HasWeakDeriv.eq_of_source (hh (f+g)) (HasWeakDeriv.add (hh f) (hh g))
      (Hs.repr_add f g)).trans (((second_mem i j f).repr_toHs ℝ).add
        ((second_mem i j g).repr_toHs ℝ)).symm
  map_smul' c f := by
    apply Hs.ext
    refine ((second_mem i j (c • f)).repr_toHs ℝ).trans ?_
    refine EventuallyEq.trans ?_ (Hs.repr_smul c _).symm
    have hh (u : Scalar) := (Hs.localSobolev u).weak (secondIndex i j)
    refine (HasWeakDeriv.eq_of_source (hh (c • f)) (HasWeakDeriv.smul (hh f) c)
      (Hs.repr_smul c f)).trans ?_
    exact ((second_mem i j f).repr_toHs ℝ).symm.const_smul c

theorem second_ae (i j : Fin 3) (f : Scalar) :
    Hs.repr (second i j f) =ᵐ[vol ⊤] derivative ⊤ (unitIndex i + unitIndex j) (Hs.repr f) :=
  (second_mem i j f).repr_toHs ℝ

theorem second_norm (i j : Fin 3) (f : Scalar) : ‖second i j f‖ = ‖f.val (secondIndex i j)‖ := by
  change ‖(second_mem i j f).toHs ℝ‖ = _
  rw [MemWeighted.norm_toHs,weightedNorm_zero,Lp.norm_def,← eLpNorm_congr_ae
    (Hs.weighted_eq f (secondIndex i j))]
  simp only [second_factor i j]
  rfl

theorem second_sq (i : Fin 3) (f : Scalar) :
    (∑ j, ‖second i j f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  simp only [second_norm]
  change _ ≤ ‖f.val‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map (secondIndex i))) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_map]

/-- Each component of D div on vector fields. -/
def source (j : Fin 3) : Column →ₗ[ℝ] Source :=
  ∑ i, (second i j).comp (read i)

theorem source_apply (j : Fin 3) (Z : Column) :
    source j Z = ∑ i, second i j (read i Z) := by
  simp only [source,LinearMap.sum_apply,LinearMap.comp_apply]

theorem source_ae (j : Fin 3) (Z : Column) :
    Hs.repr (source j Z) =ᵐ[vol ⊤]
      fun x => ∑ i, hessian ⊤ (fun y => Hs.repr Z y i) x i j := by
  rw [source_apply]
  refine (repr_sum _).trans ?_
  have he (i) := (second_ae i j (read i Z)).trans
    (HasWeakDeriv.eq_of_source ((Hs.localSobolev (read i Z)).weak (secondIndex i j))
      ((vec_mem.mp (Hs.mem Z) i).1.weak (secondIndex i j)) (read_ae i Z))
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem source_sq (Z : Column) : ∑ j, ‖source j Z‖ ^ 2 ≤ 3 * ‖Z‖ ^ 2 := by
  calc
    _ ≤ ∑ j, 3 * ∑ i, ‖second i j (read i Z)‖ ^ 2 := Finset.sum_le_sum fun j _ => by
      rw [source_apply]
      simpa only [Nat.cast_ofNat] using norm_sum_sq (fun i => second i j (read i Z))
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_comm,← read_sq Z]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => second_sq i (read i Z))
        (by norm_num)

end Curvature.Weighted.Anchored
