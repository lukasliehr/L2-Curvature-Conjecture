import Curvature.Coulomb.Restart.Supremum
import Curvature.Coulomb.Window.LengthProducts

/-!
# The action of `X` on `H¹` by a bilinear map of the values

For Lemma `st:coulomb-restart:remainder`. Let `β` be bilinear on finite dimensional Euclidean
spaces with `|β(a,b)| ≤ c|a||b|`. For a smooth function `v` of compact support the operator
`F ↦ β(v,F)` on one-forms of class `H¹_ext` is bounded by
`c (4C_S^{3/2} + (1+C_S)²) ‖v‖_X`. It therefore extends to all `v` in `X`, and the value of the
extension is the pointwise product with the continuous representative.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Connection.Buffer (Cb zero)
open Einstein.Iteration (productL2 productL2_ae)
open Mixed (derivs)
open Sobolev (axis classicalGradient)
open Window (EquivalentNorm mulH value_mulH gradient_mulH testH testH_ae testH_dense)

local notation "I" => 𝓘(ℝ, X)

section Maps

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem formMap_norm_le (T : V →L[ℝ] W) : ‖formMap T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F => ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg T),
    ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- The action on the components as a continuous linear map of the operator. -/
def formMapL (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    (V →L[ℝ] W) →L[ℝ] Form V →L[ℝ] Form W :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ) (E := V →L[ℝ] W)
    (F := Form V →L[ℝ] Form W) ⟨⟨formMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun T =>
      (formMap_norm_le T).trans_eq (one_mul _).symm

theorem formMapL_apply (T : V →L[ℝ] W) : formMapL V W T = formMap T := rfl

omit [FiniteDimensional ℝ V] in
theorem derivs_support (α : Sobolev.MultiIndex 3) {φ : X → V} (hc : HasCompactSupport φ) :
    HasCompactSupport (derivs axis α φ) := by
  suffices hh : tsupport (derivs axis α φ) ⊆ tsupport φ from
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hh
  unfold Mixed.derivs
  induction (Mixed.word α).map axis with
  | nil => exact Subset.rfl
  | cons v l ih => exact (tsupport_fderiv_apply_subset ℝ v).trans ih

omit [FiniteDimensional ℝ V] in
/-- The derivatives of a test function are bounded. -/
theorem test_class (r : ℕ) (φ : Sobolev.Homogeneous.Test V) :
    ∃ u : Cb r V, Cb.field u = φ := by
  refine (Cb.exists_iff r φ).mpr ⟨φ.contDiff.of_le (by exact_mod_cast le_top), fun α => ?_⟩
  have hs : Continuous (derivs axis α.val φ) := (contDiffOn_univ.mp
    (Mixed.smooth_derivs axis φ.contDiff.contDiffOn isOpen_univ α.val)).continuous
  obtain ⟨M, hM⟩ := hs.bounded_above_of_compact_support (derivs_support α.val φ.hasCompactSupport)
  exact ⟨M, hM⟩

end Maps

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The pointwise bound for the continuous representative. -/
theorem sup_bound (v : Elliptic.X ℝ V) (x : X) :
    ‖v.representative x‖ ≤ supConstant C_S * (S.normX V).size v := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨u, hu, -, -, hb⟩ := homogeneous_sup S.sobolev (S.isX v)
  have he : ⇑u = v.representative :=
    v.representative_unique (map_continuous u) ((ae_density S.riem).mp hu)
  rw [← he]
  exact hb x

/-- The Sobolev inequality for one-forms of class `H¹_ext`. -/
theorem interpolate_six (F : H1 ℝ (Form V)) : Mem S.riem 6 (fieldOne F.value) ∧
    size S.riem 6 (fieldOne F.value) ≤ (1 + C_S) * (S.normH V).size F := by
  letI := FiniteDimensional.complete ℝ V
  have hp : (0:ℝ) ≤ 1 + C_S := add_nonneg zero_le_one S.sobolev.1
  obtain ⟨φ, hφ, hc, ht⟩ := testH_dense F
  have ha (n : ℕ) := testH_ae (hφ n) (hc n)
  have hn (n : ℕ) : eLpNorm (length S.riem (fieldOne (φ n))) 6 (volumeMeasure S.riem) ≤
      ENNReal.ofReal ((1 + C_S) * (S.normH V).size (testH (hφ n) (hc n))) := by
    have hf := fieldOne_congr (ha n).1
    have hh : IsH1 S.riem (fieldOne (φ n)) (fieldTwo (S.covL V (testH (hφ n) (hc n)))) := by
      have h := S.isH1 (testH (hφ n) (hc n))
      have hf' := (ae_density S.riem).mpr hf
      exact ⟨h.value.congr hf', h.derivative, h.weak.congr S.riem hf' (.of_forall fun _ => rfl)⟩
    obtain ⟨hm, hs⟩ := smooth_interpolate S.sobolev S.slice (smooth_fieldOne (hφ n)) hh
      (p := 6) ⟨by norm_num, le_rfl⟩
    rw [S.normH_eq (hf.mono fun _ hx => hx.symm) (.of_forall fun _ => rfl)] at hs
    exact (ENNReal.le_ofReal_iff_toReal_le hm.finite.ne
      (mul_nonneg hp ((S.normH V).nonneg _))).mpr hs
  have hl : Tendsto (fun n => ENNReal.ofReal ((1 + C_S) * (S.normH V).size (testH (hφ n) (hc n))))
      atTop (𝓝 (ENNReal.ofReal ((1 + C_S) * (S.normH V).size F))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((((S.normH V).continuous.tendsto F).comp ht).const_mul _)
  have hv : Tendsto (fun n => (testH (hφ n) (hc n)).value) atTop (𝓝 F.value) :=
    ((Elliptic.previousSlot (ContinuousLinearMap.id ℝ (L2Field (Form V)))).continuous.tendsto
      F).comp ht
  have hd := S.length_tendsto (slotsOne V) hv (U := fieldOne F.value)
    (W := fun n => fieldOne (φ n)) (.of_forall (congrFun (slotArray_one _))) fun n => by
      filter_upwards [(ha n).1] with x hx
      rw [slotArray_one, Function.comp_apply, hx]
  have hm (n : ℕ) : Mem S.riem 2 (fieldOne (φ n)) :=
    (S.one_mem (testH (hφ n) (hc n)).value).congr
      ((ae_density S.riem).mpr (fieldOne_congr (ha n).1))
  have h₆ := six_limit (S.one_mem F.value) hm hd hn hl
  refine ⟨⟨(S.one_mem F.value).borel, h₆.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hp ((S.normH V).nonneg _)) h₆

end RegularLeaf
end Curvature.Coulomb
