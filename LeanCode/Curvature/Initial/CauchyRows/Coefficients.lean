import Curvature.FIO.Weights.Core

/-!
# The two homogeneous coefficient spaces

Definition `st:fd091-1:rows`. Store the two weighted L² classes
with their specified norms. The underlying coefficients are recovered
by division away from the null origin. No unweighted L² condition is
placed on the representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.CauchyRows
open Angular (Space)
open FIO (Scalar H)
open FIO.Spectral (Weighted)

/-- Store λf with the sum of the two L² norms. -/
abbrev X := WithLp 1 (Scalar × Scalar)

/-- Store λ²f with the Hilbert pair norm. -/
abbrev DotX₂ := WithLp 2 (Scalar × Scalar)

def square : DotX₂ ≃ₗᵢ[ℂ] H where
  toFun x := FIO.Weights.pair x.fst x.snd
  invFun y := WithLp.toLp 2 (y 0,y 1)
  left_inv _ := rfl
  right_inv := FIO.Weights.pair_surj
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((FIO.Weights.pair_sq x.fst x.snd).trans (WithLp.prod_norm_sq_eq_of_L2 x).symm)

def scale : X ≃L[ℂ] H :=
  ((WithLp.prodContinuousLinearEquiv 1 ℂ Scalar Scalar).trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ Scalar Scalar).symm).trans
      square.toContinuousLinearEquiv

theorem norm_eq (x : X) : ‖x‖ = ∑ i, ‖scale x i‖ := by
  rw [Fin.sum_univ_two]
  exact WithLp.prod_norm_eq_of_L1 x

theorem sum_le (v : H) : ∑ i, ‖v i‖ ≤ √2 * ‖v‖ := by
  rw [Fin.sum_univ_two]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),FIO.pair_norm]
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]

theorem le_scale (x : X) : ‖x‖ ≤ √2 * ‖scale x‖ := (norm_eq x).trans_le (sum_le _)

theorem scale_le (x : X) : ‖scale x‖ ≤ ‖x‖ := by
  rw [norm_eq,Fin.sum_univ_two]
  apply le_of_sq_le_sq _ (by positivity)
  rw [FIO.pair_norm]
  nlinarith [mul_nonneg (norm_nonneg (scale x 0)) (norm_nonneg (scale x 1))]

def rep (x : X) := (Weighted.scale.symm (scale x)).rep

theorem rep_measurable (x : X) (i : Fin 2) : Measurable (rep x i) :=
  Weighted.measurable _ _

theorem rep_zero (x : X) (i : Fin 2) : rep x i 0 = 0 := Weighted.zero_value _ _

theorem rep_recover (x : X) (i : Fin 2) :
    ⇑(scale x i) =ᵐ[volume] fun ξ => ‖ξ‖ • rep x i ξ := Weighted.recover _ _

theorem represents (x : X) (f : Fin 2 → Space → ℂ) :
    (∀ i, rep x i =ᵐ[volume] f i) ↔ ∀ i, ⇑(scale x i) =ᵐ[volume] fun ξ => ‖ξ‖ • f i ξ :=
  Weighted.represents _ _

theorem rep_ext {x y : X} (h : ∀ i, rep x i =ᵐ[volume] rep y i) : x = y :=
  scale.injective (Weighted.scale.symm.injective (Weighted.ext h))

theorem rep_mem (x : X) (i : Fin 2) : MemLp (fun ξ => ‖ξ‖ • rep x i ξ) 2 volume :=
  (Lp.memLp _).ae_eq (rep_recover x i)

theorem of_rep {f : Fin 2 → Space → ℂ}
    (h : ∀ i, MemLp (fun ξ => ‖ξ‖ • f i ξ) 2 volume) :
    ∃! x : X, ∀ i, rep x i =ᵐ[volume] f i := by
  obtain ⟨u,hu,_⟩ := Weighted.of_rep h
  let x := scale.symm (Weighted.scale u)
  have he : ∀ i, rep x i =ᵐ[volume] f i := by
    unfold rep x
    rw [scale.apply_symm_apply,Weighted.scale.symm_apply_apply]
    exact hu
  exact ⟨x,he,fun y hy => rep_ext fun i => (hy i).trans (he i).symm⟩

theorem norm_rep (x : X) :
    ‖x‖ = ∑ i, (eLpNorm (fun ξ => ‖ξ‖ • rep x i ξ) 2 volume).toReal := by
  rw [norm_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Lp.norm_def,eLpNorm_congr_ae (rep_recover x i)]

def rep₂ (x : DotX₂) (i : Fin 2) (ξ : Space) := (‖ξ‖^2)⁻¹ • square x i ξ

theorem rep₂_measurable (x : DotX₂) (i : Fin 2) : Measurable (rep₂ x i) :=
  (measurable_norm.pow_const 2).inv.smul (Lp.stronglyMeasurable _).measurable

theorem rep₂_zero (x : DotX₂) (i : Fin 2) : rep₂ x i 0 = 0 := by simp [rep₂]

theorem rep₂_recover (x : DotX₂) (i : Fin 2) :
    ⇑(square x i) =ᵐ[volume] fun ξ => ‖ξ‖^2 • rep₂ x i ξ := by
  filter_upwards [Measure.ae_ne volume (0:Space)] with ξ h
  exact (smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) _).symm

theorem represents₂ (x : DotX₂) (f : Fin 2 → Space → ℂ) :
    (∀ i, rep₂ x i =ᵐ[volume] f i) ↔
      ∀ i, ⇑(square x i) =ᵐ[volume] fun ξ => ‖ξ‖^2 • f i ξ := by
  constructor
  · intro h i
    exact (rep₂_recover x i).trans ((h i).mono fun ξ he => congrArg (‖ξ‖^2 • ·) he)
  intro h i
  filter_upwards [h i,Measure.ae_ne volume (0:Space)] with ξ he hn
  rw [rep₂,he,inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))]

theorem rep₂_ext {x y : DotX₂} (h : ∀ i, rep₂ x i =ᵐ[volume] rep₂ y i) : x = y :=
  square.injective (PiLp.ext fun i => Lp.ext (((represents₂ x (rep₂ y)).mp h i).trans
    (rep₂_recover y i).symm))

theorem rep₂_mem (x : DotX₂) (i : Fin 2) : MemLp (fun ξ => ‖ξ‖^2 • rep₂ x i ξ) 2 volume :=
  (Lp.memLp _).ae_eq (rep₂_recover x i)

theorem of_rep₂ {f : Fin 2 → Space → ℂ}
    (h : ∀ i, MemLp (fun ξ => ‖ξ‖^2 • f i ξ) 2 volume) :
    ∃! x : DotX₂, ∀ i, rep₂ x i =ᵐ[volume] f i := by
  let x := square.symm (WithLp.toLp 2 fun i => (h i).toLp _)
  have he : ∀ i, rep₂ x i =ᵐ[volume] f i := by
    rw [represents₂]
    unfold x
    rw [square.apply_symm_apply]
    exact fun i => (h i).coeFn_toLp
  exact ⟨x,he,fun y hy => rep₂_ext fun i => (hy i).trans (he i).symm⟩

theorem norm_rep₂ (x : DotX₂) :
    ‖x‖^2 = ∑ i, (eLpNorm (fun ξ => ‖ξ‖^2 • rep₂ x i ξ) 2 volume).toReal ^ 2 := by
  rw [← square.norm_map x,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [Lp.norm_def,eLpNorm_congr_ae (rep₂_recover x i)]

end Curvature.Initial.CauchyRows
