import Curvature.Optical.Bootstrap.Prefix.Positive
import Curvature.Optical.Estimates.Dominated
import Curvature.Sharp.FrameComparison.Adjoint

/-!
# Multiplication of continuous paths on a closed prefix

For `st:fd113-1:graph-source`, continuity of the input is in the
spatial L² norm. For the fixed-vector term use actual representatives
in dominated convergence, so the exceptional sets in the output
classes can vary with time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.ClassicalPath

open Sharp (X)
open Sharp.Frame (multiply multiply_ae)
open Heat.Parameter (Time)
open Sobolev (L2Class)

variable {s : ℝ} {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    {u w : PlaneEvent → E}

theorem congr (h : ClassicalPath (s := s) u) (he : EqOn u w (Planar.strip s)) :
    ClassicalPath (s := s) w := by
  obtain ⟨v,hv,he'⟩ := h
  exact ⟨v,hv,fun t => (he' t).trans (.of_forall fun x => he ⟨t.property,mem_univ _⟩)⟩

theorem add (h : ClassicalPath (s := s) u) (k : ClassicalPath (s := s) w) :
    ClassicalPath (s := s) (fun z => u z + w z) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨x,hx,hx'⟩ := k
  exact ⟨_,hv.add hx,fun t => (Lp.coeFn_add _ _).trans ((he t).add (hx' t))⟩

variable [NormedSpace ℝ E]

theorem map [NormedSpace ℝ V] (h : ClassicalPath (s := s) u) (T : E →L[ℝ] V) :
    ClassicalPath (s := s) (fun z => T (u z)) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨_,(T.compLpL 2 volume).continuous.comp hv,
    fun t => (T.coeFn_compLpL (v t)).trans ((he t).fun_comp T)⟩

theorem smul {m : PlaneEvent → ℝ} {B : ℝ} (h : ClassicalPath (s := s) u)
    (hm : ContinuousOn m (Planar.strip s)) (hb : ∀ z ∈ Planar.strip s, ‖m z‖ ≤ B) :
    ClassicalPath (s := s) (fun z => m z • u z) := by
  obtain ⟨v,hv,he⟩ := h
  have hh (t : Time s) : MemLp (fun x => m (t,x)) ⊤ volume :=
    ⟨(hm.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨t.property,mem_univ x⟩)).aestronglyMeasurable,
      (eLpNormEssSup_le_of_ae_bound (.of_forall fun x => hb (t,x)
        ⟨t.property,mem_univ _⟩)).trans_lt ENNReal.ofReal_lt_top⟩
  let T (t : Time s) := multiply (E := E) (hh t)
  have ht (t : Time s) (f : L2Class 2 E) : ‖T t f‖ ≤ B * ‖f‖ := by
    have hc : 0 ≤ B := (norm_nonneg _).trans (hb (t,0) ⟨t.property,mem_univ _⟩)
    rw [Lp.norm_def,Lp.norm_def]
    have hn : eLpNorm (T t f) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
      filter_upwards [multiply_ae (hh t) f] with x hx
      rw [show T t f x = _ from hx,norm_smul]
      exact mul_le_mul_of_nonneg_right (hb _ ⟨t.property,mem_univ _⟩) (norm_nonneg _)
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).2.ne) hn).trans_eq
      (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc])
  refine ⟨fun t => T t (v t),continuous_iff_continuousAt.mpr fun t => ?_,fun t => ?_⟩
  · have h₁ : Tendsto (fun r => T r (v r-v t)) (𝓝 t) (𝓝 0) := by
      have hh' := (((hv.tendsto t).sub_const (v t)).norm).const_mul B
      rw [sub_self,norm_zero,mul_zero] at hh'
      exact squeeze_zero_norm (fun r => ht r _) hh'
    have h₂ : Tendsto (fun r => T r (v t)) (𝓝 t) (𝓝 (T t (v t))) := by
      let g := fun (r : Time s) (x : X) => m (r,x) • v t x
      have hg (r : Time s) : MemLp (g r) 2 volume :=
        (Lp.memLp (T r (v t))).ae_eq (multiply_ae (hh r) _)
      have hd : Integrable (fun x => ‖v t x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      have hp (x : X) : Continuous (fun r : Time s => g r x) :=
        (hm.comp_continuous (continuous_subtype_val.prodMk continuous_const)
          (fun r => ⟨r.property,mem_univ _⟩)).smul continuous_const
      have hi := dominated_l2 (l := 𝓝 t) hg (hg t) (.of_forall fun x => (hp x).tendsto t)
        (hd.const_mul ((2*B)^2)) (.of_forall fun r => .of_forall fun x => by
          rw [← mul_pow]
          have hy (a : Time s) : ‖g a x‖ ≤ B * ‖v t x‖ := by
            dsimp only [g]
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hb _ ⟨a.property,mem_univ _⟩) (norm_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            ((add_le_add (hy r) (hy t)).trans_eq (by ring))) 2)
      have he' (r : Time s) : (hg r).toLp _ = T r (v t) :=
        Lp.ext ((hg r).coeFn_toLp.trans (multiply_ae (hh r) _).symm)
      simp_rw [he'] at hi
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hi
    simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add] using h₁.add h₂
  filter_upwards [multiply_ae (hh t) (v t),he t] with x hx hy
  exact hx.trans (congrArg (m (t,x) • ·) hy)

end Curvature.Optical.Bootstrap.ClassicalPath
