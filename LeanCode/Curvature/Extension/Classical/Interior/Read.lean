import Curvature.Extension.Classical.Interior.Representatives
import Curvature.Extension.Radial.RightInverse.Source
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Restriction of source classes to an arbitrary shell

The source norm is the exact weighted L² norm of the pair. In particular
the restriction to unweighted L² has norm at most one. This restriction
is continuous linear, so all derivatives of a parameter-dependent
source class can be restricted without choosing pointwise evaluations.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

attribute [local instance] Residual.sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

def field (u : Y) (x : X) : SourceValue := WithLp.toLp 2 (u.fst.repr x, u.snd.repr x)

theorem field_ae {u : Y} {f : X → SourceValue} (h : RepresentsY u f) :
    field u =ᵐ[volume] f := by
  filter_upwards [h.1,h.2] with x hx hy
  rw [field,hx,hy]
  rfl

theorem field_measurable (u : Y) : AEStronglyMeasurable (field u) volume :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).symm.continuous.comp_aestronglyMeasurable
    ((Radial.zRepr_measurable u.fst).prodMk (Radial.zRepr_measurable u.snd))

private theorem l2_sq {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) two_ne_zero

theorem field_norm (u : Y) :
    eLpNorm (fun x => p x • field u x) 2 volume = ENNReal.ofReal ‖u‖ := by
  have he (x : X) : ‖p x • field u x‖ₑ ^ 2 =
      ‖p x • u.fst.repr x‖ₑ ^ 2 + ‖p x • u.snd.repr x‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), pair_sq,
      ofReal_norm, ofReal_norm]
    rfl
  apply (ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0))
  dsimp only
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
    pair_sq, Radial.zNorm, Radial.zNorm, l2_sq, l2_sq, l2_sq]
  simp_rw [he]
  exact lintegral_add_left' ((Radial.zMem u.fst).1.enorm.pow_const _) _

theorem field_bound (S : Set X) (u : Y) :
    eLpNorm (field u) 2 (volume.restrict S) ≤ ENNReal.ofReal ‖u‖ := by
  rw [← field_norm u]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_mono fun x => ?_)
  rw [norm_smul,Real.norm_of_nonneg (p_pos _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (by simp [p])

theorem field_mem (S : Set X) (u : Y) : MemLp (field u) 2 (volume.restrict S) :=
  ⟨(field_measurable u).restrict, (field_bound S u).trans_lt ENNReal.ofReal_lt_top⟩

theorem field_add (u v : Y) : field (u+v) =ᵐ[volume] field u + field v := by
  filter_upwards [Residual.on_volume (Space.repr_add u.fst v.fst),
    Residual.on_volume (Space.repr_add u.snd v.snd)] with x hx hy
  change WithLp.toLp 2 ((u.fst + v.fst).repr x, (u.snd + v.snd).repr x) = _
  rw [hx,hy]
  rfl

theorem field_smul (t : ℝ) (u : Y) : field (t • u) =ᵐ[volume] t • field u := by
  filter_upwards [Residual.on_volume (Space.repr_smul t u.fst),
    Residual.on_volume (Space.repr_smul t u.snd)] with x hx hy
  change WithLp.toLp 2 ((t • u.fst).repr x, (t • u.snd).repr x) = _
  rw [hx,hy]
  rfl

def readSource (S : Set X) : Y →L[ℝ] Lp SourceValue 2 (volume.restrict S) := by
  let L : Y →ₗ[ℝ] Lp SourceValue 2 (volume.restrict S) :=
    { toFun := fun u => (field_mem S u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (field_add u v))
      map_smul' := fun t u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (field_smul t u)) }
  refine L.mkContinuous 1 fun u => ?_
  rw [one_mul]
  change ‖(field_mem S u).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (field_bound S u)

theorem readSource_ae (S : Set X) (u : Y) :
    ⇑(readSource S u) =ᵐ[volume.restrict S] field u := (field_mem S u).coeFn_toLp

theorem readSource_bound (S : Set X) (u : Y) : ‖readSource S u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (readSource_ae _ _)]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (field_bound S u)

end Curvature.Extension.Classical.Interior
