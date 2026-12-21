import Curvature.Parabolic.EnergySpace.Unique
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Completeness of the path space

For `sc:parabolic:heat-inverse`, the lift relation passes to the
limit along a subsequence. The primitive relation passes to the limit
at every time by boundedness of the partial time integral. No compact
embedding of spatial endpoints is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Parabolic.Energy

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hT : 0 < T) (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y)

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
include hT in
theorem primitive_bound (v : Square T X) (t : Times T) :
    ‖primitive v t‖ ≤ √T * ‖v‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm,ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h := l1_bound v hT
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  exact (lintegral_mono' (measure_le t) le_rfl).trans h

def primCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X]
    (hT : 0 < T) (t : Times T) : Square T X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun v => primitive v t
      map_add' v w := primitive_add v w t
      map_smul' c v := primitive_smul c v t }
    (√T) (fun v => primitive_bound hT v t)

theorem closed : IsClosed (space hT i j : Set (Triple T X Y Z)) := by
  apply IsSeqClosed.isClosed
  intro u w hu hw
  have hp : Tendsto (fun n => (u n).fst) atTop (𝓝 w.fst) :=
    ((WithLp.fstL 1 𝕜 _ _).continuous.tendsto w).comp hw
  have hh : Tendsto (fun n => (u n).snd) atTop (𝓝 w.snd) :=
    ((WithLp.sndL 1 𝕜 _ _).continuous.tendsto w).comp hw
  have hl : Tendsto (fun n => (u n).snd.fst) atTop (𝓝 w.snd.fst) :=
    ((WithLp.fstL 1 𝕜 _ _).continuous.tendsto w.snd).comp hh
  have hv : Tendsto (fun n => (u n).snd.snd) atTop (𝓝 w.snd.snd) :=
    ((WithLp.sndL 1 𝕜 _ _).continuous.tendsto w.snd).comp hh
  have he (t : Times T) : Tendsto (fun n => (u n).fst t) atTop (𝓝 (w.fst t)) :=
    ((ContinuousMap.evalCLM 𝕜 t).continuous.tendsto w.fst).comp hp
  constructor
  · obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
    have hu' (n : ℕ) : ∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T,
        j ((u n).snd.fst r) = (u n).fst ⟨r,hr⟩ := (hu n).1
    filter_upwards [hk',ae_all_iff.mpr hu'] with r hr h t
    exact tendsto_nhds_unique ((j.continuous.tendsto _).comp hr)
      (((he ⟨r,t⟩).comp hk.tendsto_atTop).congr' (.of_forall fun n => (h (k n) t).symm))
  · intro t
    have h₀ : Tendsto (fun n => i ((u n).fst t)) atTop (𝓝 (i (w.fst t))) :=
      (i.continuous.tendsto _).comp (he t)
    have h₁ : Tendsto (fun n => i ((u n).fst (start hT)) + primitive (u n).snd.snd t) atTop
        (𝓝 (i (w.fst (start hT)) + primitive w.snd.snd t)) :=
      ((i.continuous.tendsto _).comp (he (start hT))).add
        (((primCLM 𝕜 hT t).continuous.tendsto w.snd.snd).comp hv)
    exact tendsto_nhds_unique (h₀.congr' (.of_forall fun n => (hu n).2 t)) h₁

instance complete [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] :
    CompleteSpace (space hT i j) :=
  (closed hT i j).isComplete.completeSpace_coe

theorem zero_closed : IsClosed (zero hT i j : Set (space hT i j)) := by
  have hp : Continuous (fun u : space hT i j => u.val.fst) :=
    (WithLp.fstL 1 𝕜 _ _).continuous.comp continuous_subtype_val
  have hi : Continuous (fun u : space hT i j => initial u) :=
    (ContinuousMap.evalCLM 𝕜 (start hT)).continuous.comp hp
  exact isClosed_eq hi continuous_const

instance zero_complete [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] :
    CompleteSpace (zero hT i j) :=
  (zero_closed hT i j).isComplete.completeSpace_coe

end Curvature.Parabolic.Energy
