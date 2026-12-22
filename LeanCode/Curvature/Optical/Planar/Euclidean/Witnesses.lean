import Curvature.Optical.Planar.Euclidean.RealComponents

/-!
# Reassembling the componentwise multiplier hypotheses

Separate gradient witnesses can be put in a single list. On real
data first take their real parts using the bounded projection on
complex scalars. The L² gradient term and the ray supremum are
finite for the list whenever they are finite componentwise.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean
open Sharp (X slab time coord)
open Sobolev (L2Class Gradient)
open Sobolev.Complexified (embed)

variable {T : ℝ} {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]

section Complex
variable [InnerProductSpace ℂ V] (b : OrthonormalBasis ι ℂ V)
    {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V}

theorem components_iff :
    (∃ g, Components b T v g) ↔
      ∀ i, ∃ d, Sharp.HasM T (coord b i ∘ v) d := by
  constructor
  · rintro ⟨g,hg⟩ i
    exact ⟨_,hg i⟩
  intro h
  choose d hd using h
  let g (z : ℝ × X) : Gradient 2 V :=
    WithLp.toLp 2 fun a => b.repr.symm (WithLp.toLp 2 fun i => d i z a)
  refine ⟨g,fun i => ?_⟩
  have he : Sharp.Lists.gradPost ((coord b i).restrictScalars ℝ) ∘ g = d i := by
    funext z
    apply PiLp.ext
    intro a
    change b.repr (b.repr.symm (WithLp.toLp 2 fun j => d j z a)) i = d i z a
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  exact hd i

theorem gradient_mem (h : Components b T v g) : MemLp g 2 (slab T) := by
  apply memLp_piLp_iff.mpr
  intro a
  have hh : MemLp (fun z => b.repr (g z a)) 2 (slab T) :=
    memLp_piLp_iff.mpr fun i => (h i).gradient.eval_piLp a
  have he := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hh
  simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,LinearIsometryEquiv.symm_apply_apply] using he

theorem Q_finite (h : Components b T v g) : Sharp.Q T v < ⊤ := by
  let d (i : ι) := Sharp.Q T (coord b i ∘ v)
  have hd : ∑ i, d i < ⊤ := ENNReal.sum_lt_top.mpr (fun i _ => (h i).finite)
  refine lt_of_le_of_lt ?_ hd
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_all_iff.mpr (fun i => Sharp.ray_le T (coord b i ∘ v)),
    ae_all_iff.mpr (fun i => (h i).measurable.prodMk_right)] with x hx hm
  let f (i : ι) (s : ℝ) := coord b i (v (s,x)) • b i
  have hf (i) : AEStronglyMeasurable (f i) (time T) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (b i)).continuous.comp_aestronglyMeasurable (hm i)
  have he : (fun s => v (s,x)) = ∑ i, f i := by
    funext s
    rw [Finset.sum_apply]
    exact (b.sum_repr _).symm
  rw [enorm_eq_self,he]
  refine (eLpNorm_sum_le (fun i _ => hf i) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (Finset.sum_le_sum (fun i _ => ?_))
  refine le_trans (le_of_eq ?_) (hx i)
  exact eLpNorm_congr_norm_ae (.of_forall fun s => by
    change ‖coord b i (v (s,x)) • b i‖ = ‖coord b i (v (s,x))‖
    rw [norm_smul,b.norm_eq_one,mul_one])

theorem multiplier_finite (h : Components b T v g) :
    eLpNorm g 2 (slab T) + Sharp.Q T v < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(gradient_mem b h).2,Q_finite b h⟩

end Complex

section Real
variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V}

set_option maxHeartbeats 550000 in
theorem real_components_exist :
    (∃ g, RealComponents b T v g) ↔
      ∀ i, ∃ d, Sharp.HasM T (fun z => (b.repr (v z) i : ℂ)) d := by
  constructor
  · rintro ⟨g,hg⟩ i
    exact ⟨_,(real_components_iff b).mp hg i⟩
  intro h
  choose d hd using h
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  let g (z : ℝ × X) : Gradient 2 V :=
    WithLp.toLp 2 fun a => b.repr.symm (WithLp.toLp 2 fun i => (d i z a).re)
  refine ⟨g,(real_components_iff b).mpr fun i => ?_⟩
  have he : (fun z => (WithLp.toLp 2 fun a => (b.repr (g z a) i : ℂ) : Gradient 2 ℂ)) =
      Sharp.Lists.gradPost L ∘ d i := by
    funext z
    apply PiLp.ext
    intro a
    change (b.repr (b.repr.symm (WithLp.toLp 2 fun j => (d j z a).re)) i : ℂ) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [he]
  refine ⟨(hd i).measurable,(hd i).finite,Sharp.Lists.gradPost_mem L (hd i).gradient,?_⟩
  have hw := Sharp.Lists.gradPost_weak (T := T) (u := fun z => (b.repr (v z) i : ℂ))
    (g := d i) L (hd i).weak
  have ht (x : ℝ) : L (x:ℂ) = (x:ℂ) := rfl
  simpa only [ht,Function.comp_apply] using hw

theorem real_multiplier_finite (h : RealComponents b T v g) :
    eLpNorm g 2 (slab T) + Sharp.Q T v < ⊤ := by
  rw [← grad_embed T g,← Q_embed T v]
  exact multiplier_finite (Sharp.complexBasis b) h

end Real
end Curvature.Optical.Planar.Euclidean
