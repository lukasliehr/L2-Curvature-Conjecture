import Curvature.Weighted.Euclidean.Solution

/-!
# The scalar Laplacian on weighted classes

In `sc:weighted-elliptic:euclidean`, the diagonal entries occur once
in both the ordered norm and the multi-index norm. Use their actual
coordinates on the closed weighted graph to prove linearity and the
forward estimate for the latter norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy Mixed


abbrev DomainSpace := Curvature.Weighted.Hs ℝ ℝ ⊤ 2 (-1/2)
abbrev TargetSpace := Curvature.Weighted.L2 ℝ ℝ ⊤ (-5/2)

private def diagonal : Fin 3 ↪ JetIndex 2 where
  toFun i := ⟨unitIndex i + unitIndex i,mem_indices.mpr (by simp)⟩
  inj' i j he := by
    have hh := congrArg (fun a : JetIndex 2 => a.val i) he
    by_contra hn
    simp [unitIndex,hn] at hh

def laplaceClass (u : DomainSpace) : TargetSpace :=
  (mem_source.mpr (laplace_mem (Hs.mem u))).toHs ℝ

theorem laplaceClass_eq (u : DomainSpace) :
    Hs.repr (laplaceClass u) =ᵐ[volume] laplace (Hs.repr u) := by
  rw [← vol_top]
  exact (mem_source.mpr (laplace_mem (Hs.mem u))).repr_toHs ℝ

private theorem target_ext {a b : TargetSpace} (he : a.val (zeroIndex 0) = b.val (zeroIndex 0)) :
    a = b := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  rw [jetIndex_zero i]
  exact he

private theorem laplace_slot (u : DomainSpace) :
    (laplaceClass u).val (zeroIndex 0) = ∑ i, u.val (diagonal i) := by
  have h := Hs.weighted_eq (laplaceClass u) (zeroIndex 0)
  have he := laplaceClass_eq u
  rw [← vol_top] at he
  apply Lp.ext
  apply h.symm.trans
  apply EventuallyEq.trans _ (Lp.coeFn_finsetSum _ (fun i => u.val (diagonal i))).symm
  have hd (i) := Hs.weighted_eq u (diagonal i)
  filter_upwards [he,ae_all_iff.mpr hd] with x hx hD
  rw [weightedPartial,zeroIndex_val,derivative_zero,hx,laplace,Elliptic.laplacian,Finset.smul_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hD i,weightedPartial]
  change factor _ 0 x • derivative ⊤ (unitIndex i + unitIndex i) (Hs.repr u) x =
    factor _ (unitIndex i + unitIndex i) x • _
  norm_num [factor,exponent]
  exact Or.inl rfl

def laplaceLinear : DomainSpace →ₗ[ℝ] TargetSpace where
  toFun := laplaceClass
  map_add' u v := by
    apply target_ext
    change (laplaceClass (u+v)).val _ = (laplaceClass u).val (zeroIndex 0) +
      (laplaceClass v).val (zeroIndex 0)
    rw [laplace_slot,laplace_slot,laplace_slot,← Finset.sum_add_distrib]
    rfl
  map_smul' c u := by
    apply target_ext
    change (laplaceClass (c • u)).val _ = c • (laplaceClass u).val (zeroIndex 0)
    rw [laplace_slot,laplace_slot,Finset.smul_sum]
    rfl

theorem target_norm (v : TargetSpace) : ‖v‖ = n₂ (weight • Hs.repr v) := by
  rw [Hs.norm_eq,source_norm]
  rfl

theorem laplace_norm_le (u : DomainSpace) : ‖laplaceLinear u‖ ≤ Real.sqrt 3 * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖laplaceLinear u‖ ^ 2 = ‖(laplaceClass u).val (zeroIndex 0)‖ ^ 2 := by
    change ‖(laplaceClass u).val‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single (zeroIndex 0)]
    · intro a _ ha
      exact (ha (jetIndex_zero a)).elim
    · simp
  rw [he,laplace_slot,mul_pow,Real.sq_sqrt (by norm_num)]
  refine (norm_sum_sq (fun i => u.val (diagonal i))).trans ?_
  rw [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change _ ≤ ‖u.val‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun a => ‖u.val a‖ ^ 2) (Finset.subset_univ (Finset.univ.map diagonal))
    (fun _ _ _ => sq_nonneg _)
  rwa [Finset.sum_map] at hs

def operator : DomainSpace →L[ℝ] TargetSpace :=
  laplaceLinear.mkContinuous (Real.sqrt 3) laplace_norm_le

theorem operator_eq (u : DomainSpace) : Hs.repr (operator u) =ᵐ[volume] laplace (Hs.repr u) :=
  laplaceClass_eq u

theorem operator_bound : ‖operator‖ ≤ Real.sqrt 3 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) laplace_norm_le

theorem operator_injective : Function.Injective operator := by
  intro u v he
  apply Hs.ext
  apply ae_restrict_of_ae
  refine solution_unique (Hs.mem u) (Hs.mem v) ((operator_eq u).symm.trans ?_)
  rw [he]
  exact operator_eq v

theorem laplace_congr {f z : X → ℝ} (hf : LocalSobolev ⊤ 2 f) (he : f =ᵐ[volume] z) :
    laplace f =ᵐ[volume] laplace z := by
  rw [← vol_top] at he ⊢
  have hd (i) := hf.derivative_congr he (diagonal i)
  filter_upwards [ae_all_iff.mpr hd] with x hx
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hx i

theorem operator_surjective : Function.Surjective operator := by
  intro v
  obtain ⟨z,hz,he,_⟩ := exists_solution (mem_source.mp (Hs.mem v))
  let u := hz.toHs ℝ
  have hu : Hs.repr u =ᵐ[volume] z := by rw [← vol_top]; exact hz.repr_toHs ℝ
  refine ⟨u,Hs.ext ?_⟩
  apply ae_restrict_of_ae
  exact (operator_eq u).trans ((laplace_congr (Hs.localSobolev u) hu).trans he)

end Curvature.Weighted.Euclidean
