import Curvature.Initial.ForcedStrip.FirstNormal.Half.Product
import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Second
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Frame
import Curvature.Initial.ForcedStrip.VectorTrace.Time

/-!
# The scalar q in the horizontal half-order norm

Lemma 49.22 (`st:initial-angular:W-bounds`).
Estimate q by the full lapse gradient on each leaf and control its
tangential gradient by the strip bound. This uses no second normal
derivative of the lapse.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

open LapseMultipliers (coefficientField)
open VectorTrace.Elliptic (form_le normal_length)

/-- Integrate a pointwise sum with two nonnegative coefficients. -/
theorem time_sum {u f h : ℝ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hu : AEMeasurable u timeMeasure) (hf : AEMeasurable f timeMeasure)
    (hh : AEMeasurable h timeMeasure) (he : ∀ᵐ s ∂timeMeasure, u s ≤ A*f s + B*h s) :
    timeLp 2 u ≤ A * timeLp 2 f + B * timeLp 2 h := by
  rw [timeLp,timeLp,timeLp,if_pos hu,if_pos hf,if_pos hh]
  have h₁ := (aemeasurable_const (b := A)).mul hf
  have h₂ := (aemeasurable_const (b := B)).mul hh
  refine le_trans (eLpNorm_mono_enorm_ae ?_) ((eLpNorm_add_le h₁.aestronglyMeasurable
    h₂.aestronglyMeasurable (by norm_num)).trans (add_le_add ?_ ?_))
  · simpa only [enorm_eq_self,Pi.add_apply,Pi.mul_apply] using he
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hf.aestronglyMeasurable
      (.of_forall fun s => by simp)
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hh.aestronglyMeasurable
      (.of_forall fun s => by simp)

theorem time_fixed {u f : ℝ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hu : AEMeasurable u timeMeasure) (hf : AEMeasurable f timeMeasure)
    (he : ∀ᵐ s ∂timeMeasure, u s ≤ A*f s + B) :
    timeLp 2 u ≤ A * timeLp 2 f + B * 2 := by
  have hb : timeLp 2 (fun _ => (1:ℝ≥0∞)) = 2 := by
    rw [timeLp,if_pos aemeasurable_const,VectorTrace.Time.time_const,one_mul]
  conv_rhs => rhs; rhs; rw [← hb]
  exact time_sum hu hf aemeasurable_const (he.mono fun s hs => by rwa [mul_one])

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {x : Ambient} {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    (hs : s ∈ times 2)

include H hs

theorem scalar_column (hf : Regular (F.S w) f) :
    Leaf.columnNorm F g w s (Leaf.derivativeColumns F g w (coefficientField f)) =
      leafLp F g w s 2 (vectorSize g (F.dP g w f)) := by
  have hz : Regular (F.S w) (fun _ => (0:ℝ)) :=
    fun _ _ => ⟨univ,fun _ => 0,isOpen_univ,trivial,contDiffOn_const,fun _ _ => rfl⟩
  refine eLpNorm_congr_ae (.of_forall fun y => ?_)
  let z := F.X w (s,y)
  have hx : z ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have he (i : Fin 2) :
      Leaf.tensorSize g (Leaf.derivativeColumns F g w (coefficientField f) i) z =
        Norms.length (g z) (F.tensorD g w (scalar ∘ f) z (F.leafFrame g w z i)) := by
    have hr : Leaf.part Complex.re (coefficientField f) = scalar ∘ f := rfl
    have hi : Leaf.part Complex.im (coefficientField f) = scalar ∘ (fun _ => (0:ℝ)) := rfl
    have hd : Leaf.derivativeColumns F g w (coefficientField f) i =
        Leaf.ofReal (components (fun z => F.tensorD g w (scalar ∘ f) z (F.leafFrame g w z i))) := by
      funext j t
      simp only [Leaf.derivativeColumns,hr,hi,Function.comp_def,Leaf.ofReal,components]
      have ht : F.tensorD g w (scalar ∘ (fun _ => (0:ℝ))) t (F.leafFrame g w t i) = 0 := by
        simp [Phase.tensorD,Function.comp_def,entries,array,Tensor.covar_apply]
        rfl
      simp only [Function.comp_def] at ht
      rw [ht]
      simp
    rw [hd,Leaf.tensorSize_ofReal]
    rfl
  change Leaf.columnSize g (Leaf.derivativeColumns F g w (coefficientField f)) z =
    length (g z) (F.dP g w f z)
  rw [← LapseMultipliers.scalar_tangent H hf hx,Leaf.columnSize,Phase.tensorPLength]
  simp only [he]

theorem scalar_half (hf : Regular (F.S w) f) :
    leafH F w s (1/2) f ≤ ENNReal.ofReal CL *
      (leafLp F g w s 2 f + leafLp F g w s 2 (vectorSize g (F.dP g w f))) := by
  have hCL := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne'
  by_cases hu : leafLp F g w s 2 f = ⊤
  · rw [hu,top_add,ENNReal.mul_top hCL]; exact le_top
  by_cases hd : leafLp F g w s 2 (vectorSize g (F.dP g w f)) = ⊤
  · rw [hd,add_top,ENNReal.mul_top hCL]; exact le_top
  have he : Leaf.lpRow F g w s 2 (coefficientField f) = leafLp F g w s 2 f := by
    change Leaf.lpRow F g w s 2 (Leaf.ofReal (components (scalar ∘ f))) = _
    rw [Leaf.lpRow_ofReal,show magnitude g (scalar ∘ f) = fun x => |f x| from
      funext fun _ => LapseMultipliers.scalar_length _ _]
    simp only [← Real.norm_eq_abs]
    exact eLpNorm_norm (F.pullScalar w f s)
  have hm : Leaf.SmoothRow F w s (coefficientField f) :=
    fun _ => Leaf.smooth_of_regular (hf.post Complex.ofRealCLM.contDiff) s
  have hh := H.calculus.leaf.norms.first w s hs T.scalar (coefficientField f) _
    (Or.inl ⟨hm,rfl⟩) (by rwa [he,lt_top_iff_ne_top])
    (by rwa [scalar_column H hs hf,lt_top_iff_ne_top])
  rw [he,scalar_column H hs hf,Leaf.hRow,Fintype.sum_subsingleton _ scalarSlot] at hh
  exact (slice_mono F w f s (by norm_num : (1:ℝ)/2 ≤ 1)).trans hh

local notation "C₀" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε

omit hs in
theorem q_half (w : Sphere) (hsmall : CL*ε ≤ 1/2) :
    mixedH F w 2 (1/2) (F.q g w) ≤ 4 * C₀^2 * δ := by
  let D := vectorSize g (F.dP g w (F.q g w))
  let G := vectorSize g (F.gradScalar g w (F.a g w))
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hg := LapseMultipliers.ae_leaf (LapseMultipliers.low H w).1
  have hd : stripLp F g w 2 D ≤ ENNReal.ofReal (CL*ε) :=
    (LapseMultipliers.low H w).2.2.2.1
  have hm := Volume.comparison H w hsmall
    ((LapseMultipliers.dPq_continuous H (w := w)).aestronglyMeasurable
      (Volume.closed w F).measurableSet)
  have he : mixedLp F g w 2 2 D ≤ 2 * ENNReal.ofReal (CL*ε) := by
    refine hm.2.trans (mul_le_mul' ?_ hd)
    exact (ENNReal.ofReal_le_ofReal (show √2 ≤ 2 by norm_num)).trans_eq (by norm_num)
  refine le_trans (time_fixed (Measurable.scalar_ae hq (1/2)) hm.1
    (A := C₀) (B := C₀ * ENNReal.ofReal (CL*ε)) ?_) ?_
  · filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
      hg] with s hst h₁
    have h₂ : leafLp F g w s 2 (F.q g w) ≤ leafLp F g w s 2 G := by
      refine eLpNorm_mono fun y => ?_
      let z := F.X w (s,y)
      have hz : z ∈ F.S w := F.mem w ⟨hst,trivial⟩
      change ‖form (g z) (F.N g w z) (F.gradScalar g w (F.a g w) z)‖ ≤ ‖G z‖
      rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0 ≤ G z from Real.sqrt_nonneg _)]
      refine (form_le (H.ambient.data.positive z) _ _).trans ?_
      rw [normal_length H hz,one_mul]
      exact le_rfl
    refine (scalar_half H hst hq).trans ?_
    rw [mul_add,add_comm]
    exact add_le_add le_rfl (mul_le_mul_right (h₂.trans h₁) _)
  · refine (add_le_add_left (mul_le_mul_right he _) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hc.le]
    ring

end Curvature.Initial.ForcedStrip.FirstNormal.Half
