import Curvature.Harmonic.Finish.Product.Sobolev
import Curvature.Harmonic.MetricChange.Basic
import Curvature.Analysis.GlobalInverse

/-!
# Assembling the scalar corrections

For `st:fd019-3:finish-chart`, subtract the centre value only after
the scalar estimates. The rows of the new Jacobian minus the identity
give an exact decomposition of its ordered H² norm. A single tail then
gives the smooth coordinate inverse with bounds uniform on the full space.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish

open Extension.Ball.Density
open RicciCoordinates (Mat)
open MetricChange (jac)

def correction (u : Fin 3 → X → ℝ) (x : X) : X :=
  WithLp.toLp 2 fun c => u c x - u c 0

def corrected (u : Fin 3 → X → ℝ) : X → X := id + correction u

section Single

variable {u : Fin 3 → X → ℝ}

theorem corrected_component (u : Fin 3 → X → ℝ) (x : X) (c : Fin 3) :
    corrected u x c = x c + (u c x - u c 0) := rfl

theorem correction_zero (u : Fin 3 → X → ℝ) : correction u 0 = 0 :=
  PiLp.ext fun i => sub_self (u i 0)

theorem corrected_zero (u : Fin 3 → X → ℝ) : corrected u 0 = 0 := by
  simp [corrected, correction_zero]

theorem correction_smooth (hu : ∀ c, ContDiff ℝ ∞ (u c)) : ContDiff ℝ ∞ (correction u) :=
  (contDiff_piLp 2).mpr fun c => (hu c).sub contDiff_const

theorem corrected_smooth (hu : ∀ c, ContDiff ℝ ∞ (u c)) : ContDiff ℝ ∞ (corrected u) :=
  contDiff_id.add (correction_smooth hu)

theorem corrected_gradient (hu : ∀ c, ContDiff ℝ ∞ (u c)) (c : Fin 3) :
    D₁ (fun x => corrected u x c) = fun x => Sobolev.axis c + D₁ (u c) x := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj c
  have he : (fun x => corrected u x c) = fun x => L x + (u c x - u c 0) := rfl
  rw [he]
  funext x
  have hd : DifferentiableAt ℝ (fun y => u c y - u c 0) x :=
    (df (hu c).contDiffAt).sub_const _
  rw [D₁, fderiv_fun_add L.differentiableAt hd, L.fderiv, fderiv_sub_const]
  apply PiLp.ext
  intro i
  change Sobolev.axis i c + fderiv ℝ (u c) x (Sobolev.axis i) =
    Sobolev.axis c i + fderiv ℝ (u c) x (Sobolev.axis i)
  simp [Sobolev.axis, eq_comm]

theorem corrected_jac (hu : ∀ c, ContDiff ℝ ∞ (u c)) :
    jac (corrected u) - 1 = jac (correction u) := by
  funext x
  ext i j
  simp only [Pi.sub_apply, Pi.one_apply, Matrix.sub_apply, MetricChange.jac_apply, corrected]
  rw [fderiv_add differentiableAt_id (df (correction_smooth hu).contDiffAt), fderiv_id]
  simp [Sobolev.axis, Matrix.one_apply]

private def readRow (i : Fin 3) : Mat 3 →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun A := WithLp.toLp 2 (A i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private theorem correction_row (hu : ∀ c, ContDiff ℝ ∞ (u c)) (c : Fin 3) :
    readRow c ∘ jac (correction u) = D₁ (u c) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj c
  have he : L ∘ correction u = fun x => u c x - u c 0 := rfl
  funext x
  apply PiLp.ext
  intro i
  have hd := (L.hasFDerivAt.comp x (df (correction_smooth hu).contDiffAt).hasFDerivAt).fderiv
  rw [he, fderiv_sub_const] at hd
  exact DFunLike.congr_fun hd.symm (Sobolev.axis i)

end Single

section Norm

open LimitNotation (classicalArray hSize)
open Sobolev (directional directional_contDiff)

variable {f : X → Mat 3}

private theorem row_directional (hf : ContDiff ℝ ∞ f) (i : Fin 3) (vs : List X) :
    directional vs (readRow i ∘ f) = readRow i ∘ directional vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    rw [directional, ih]
    exact DFunLike.congr_fun ((readRow i).hasFDerivAt.comp x
      (df (directional_contDiff hf vs).contDiffAt).hasFDerivAt).fderiv v

private theorem row_sq (A : Mat 3) : ‖A‖^2 = ∑ i, ‖readRow i A‖^2 := by
  rw [frobenius_norm_sq]
  exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.real_norm_sq_eq (readRow i A)).symm

private theorem array_row_sq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : X) :
    ‖classicalArray k f x‖^2 = ∑ i, ‖classicalArray k (readRow i ∘ f) x‖^2 := by
  simp only [LimitNotation.classicalArray_sq, row_directional hf, Function.comp_apply, row_sq]
  rw [Finset.sum_comm]

private theorem array_row_l2 (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    eLpNorm (classicalArray k f) 2 volume ^ 2 =
      ∑ i, eLpNorm (classicalArray k (readRow i ∘ f)) 2 volume ^ 2 := by
  have hc (i) : ContDiff ℝ ∞ (classicalArray k (readRow i ∘ f)) :=
    (contDiff_piLp 2).mpr fun _ => directional_contDiff ((readRow i).contDiff.comp hf) _
  have hm (i) : AEMeasurable (fun x => ‖classicalArray k (readRow i ∘ f) x‖ₑ ^ 2) volume :=
    (hc i).continuous.aestronglyMeasurable.enorm.pow_const _
  have hl {E : Type} [NormedAddCommGroup E] (g : X → E) :
      eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := volume) (p := 2) two_ne_zero
  simp only [hl]
  rw [← lintegral_finsetSum' _ (fun i _ => hm i)]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), array_row_sq hf,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem h2_arrays {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E}
    (hu : ContDiff ℝ ∞ u) :
    h2 univ u ^ 2 = ∑ j ∈ Finset.range 3, eLpNorm (classicalArray j u) 2 volume ^ 2 := by
  rw [h2_eq_hSize isOpen_univ hu.contDiffOn, hSize, ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_inv_rpow two_ne_zero, Measure.restrict_univ]

/-- Every mixed derivative appears with its full order and multiplicity,
and the identity holds in extended norms without a finiteness hypothesis. -/
theorem corrected_h2_sq {u : Fin 3 → X → ℝ} (hu : ∀ c, ContDiff ℝ ∞ (u c)) :
    h2 univ (jac (corrected u) - 1) ^ 2 = ∑ c, h2 univ (D₁ (u c)) ^ 2 := by
  have hf : ContDiff ℝ ∞ (jac (correction u)) :=
    MetricChange.matrixOf.contDiff.comp ((correction_smooth hu).fderiv_right (by simp))
  rw [corrected_jac hu, h2_arrays hf]
  simp only [array_row_l2 hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← correction_row hu]
  exact (h2_arrays ((readRow c).contDiff.comp hf)).symm

/-- A common scalar bound gives a quantitative estimate before taking
any limit. The factor √3 counts the three rows of the Jacobian. -/
theorem correction_bound {u : Fin 3 → X → ℝ} (hu : ∀ c, ContDiff ℝ ∞ (u c))
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ c, h2 univ (D₁ (u c)) ≤ ENNReal.ofReal δ) :
    h2 univ (jac (correction u)) ≤ ENNReal.ofReal (Real.sqrt 3 * δ) ∧
      ∀ x, ‖jac (correction u) x‖ ≤ Elliptic.C_X * (Real.sqrt 3 * δ) := by
  letI := InteriorHessian.frobeniusInner 3
  have hh : h2 univ (jac (correction u)) ≤ ENNReal.ofReal (Real.sqrt 3 * δ) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← corrected_jac hu, corrected_h2_sq hu,
      ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun c _ => pow_le_pow_left₀ zero_le (hb c) 2)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hδ]
    norm_num
  have hf : ContDiff ℝ ∞ (jac (correction u)) :=
    MetricChange.matrixOf.contDiff.comp ((correction_smooth hu).fderiv_right (by simp))
  refine ⟨hh, fun x => (h2_sup hf (hh.trans_lt ENNReal.ofReal_lt_top) x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hh)
    Elliptic.C_X_pos.le

end Norm

variable {u : ℕ → Fin 3 → X → ℝ}

theorem corrected_tendsto (hu : ∀ n c, ContDiff ℝ ∞ (u n c))
    (ht : ∀ c, Tendsto (fun n => h2 univ (D₁ (u n c))) atTop (𝓝 0)) :
    Tendsto (fun n => h2 univ (jac (corrected (u n)) - 1)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun c _ =>
    (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp (ht c)
  simp only [Function.comp_def, ENNReal.rpow_two, zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_const_zero] at h
  have h' := (ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).continuousAt.tendsto.comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < (2:ℝ)⁻¹)] at h'
  refine h'.congr fun n => ?_
  rw [Function.comp_apply, ← corrected_h2_sq (hu n), ← ENNReal.rpow_two,
    ENNReal.rpow_rpow_inv two_ne_zero]

theorem corrected_small (hu : ∀ n c, ContDiff ℝ ∞ (u n c))
    (ht : ∀ c, Tendsto (fun n => h2 univ (D₁ (u n c))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x, ‖jac (correction (u n)) x‖ ≤ 1/4 := by
  letI := InteriorHessian.frobeniusInner 3
  have hh := corrected_tendsto hu ht
  have hc := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh).const_mul Elliptic.C_X
  simp only [Function.comp_def, ENNReal.toReal_zero, mul_zero] at hc
  filter_upwards [hh.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤)),
    hc.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with n hn hn' x
  rw [corrected_jac (hu n)] at hn hn'
  have hf : ContDiff ℝ ∞ (jac (correction (u n))) :=
    MetricChange.matrixOf.contDiff.comp ((correction_smooth (hu n)).fderiv_right (by simp))
  exact (h2_sup hf hn x).trans hn'

/-- The same tail yields the global derivative bounds and the restricted
smooth chart. The global inverse restricts to the inverse on its image. -/
theorem corrected_inverse (hu : ∀ n c, ContDiff ℝ ∞ (u n c))
    (ht : ∀ c, Tendsto (fun n => h2 univ (D₁ (u n c))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (∀ x, (fderiv ℝ (corrected (u n)) x).IsInvertible ∧
        ‖fderiv ℝ (corrected (u n)) x‖ ≤ 5/4 ∧ ‖(fderiv ℝ (corrected (u n)) x).inverse‖ ≤ 4/3) ∧
      ∃ ψ : OpenPartialHomeomorph X X, ψ.source = ball 0 3 ∧
        EqOn (corrected (u n)) ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  filter_upwards [corrected_small hu ht] with n hn
  have hs := correction_smooth (hu n)
  have hd := hs.differentiable (by simp)
  have hb (x) : ‖fderiv ℝ (correction (u n)) x‖ ≤ 1/4 := by
    rw [← MetricChange.operator_jac]
    exact (opNorm_le_frobenius _).trans (hn x)
  obtain ⟨Q,hleft,hright,hQ,_,hi,_⟩ := global_inverse hs (by norm_num) (by norm_num) hb
  constructor
  · intro x
    obtain ⟨e,he,_⟩ := perturbation_equiv hd (by norm_num) hb x
    refine ⟨⟨e,he⟩, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_), ?_⟩
    · simpa only [corrected, show (1:ℝ) + 1/4 = 5/4 by norm_num] using
        (perturbation_derivative hd hb x v).2
    · exact (hi x).1.trans (by norm_num)
  · let e : X ≃ₜ X := ⟨⟨corrected (u n), Q, hleft, hright⟩,
      (corrected_smooth (hu n)).continuous, hQ.continuous⟩
    refine ⟨e.toOpenPartialHomeomorph.restrOpen (ball 0 3) isOpen_ball, ?_, fun _ _ => rfl,
      hQ.contDiffOn⟩
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact univ_inter _

end Curvature.Harmonic.Finish
