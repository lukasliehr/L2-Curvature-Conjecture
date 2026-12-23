import Curvature.Optical.Bootstrap.Frame.Constant
import Curvature.Optical.InitialCap.Expansion.Arrays
import Curvature.Optical.InitialCap.Expansion.First

/-!
# Norms of tensors on the sections

For Lemma `st:fd096-3:expansion`. The components of a tensor in the frame of the inverse square
root are ordinary functions of the graph coordinates. When they have order one half with a
constant multiple of the size, the interpolation norm of the leaf, the heat sum and the area
norms of the tensor are bounded in the same way.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Sobolev (axis)
open Sharp (X Cutoff)
open Sharp.Frame (ListSpace Word Basis₂)
open Heat (Profiles)
open Heat.Plane (Comparable)
open CutTrace (Weak Positive listSize)
open Bootstrap
open Tensor (covariantEquiv)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

section Words
variable (b : Basis₂)

theorem words_form {r : ℕ} (U : Tensor X 0 r) (w : Word (0+r)) :
    Sharp.Frame.components b 0 r U w =
      PlaneEnergy.form U (fun i => b (w (Fin.natAdd 0 i))) := by
  have hw : w = Fin.append (Fin.elim0 : Word 0) (fun i => w (Fin.natAdd 0 i)) := by
    funext i
    refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
    rw [Fin.append_right]
  conv_lhs => rw [hw]
  rw [Sharp.Frame.components_append,Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  rfl

theorem words_scalar (a : ℝ) (w : Word (0+0)) :
    Sharp.Frame.components b 0 0 ((Tensor.scalarEquiv X).symm a) w = a := by
  rw [words_form]
  exact FixedFace.form_scalar (z := (0,0)) (fun _ => a) _

theorem words_covector (f : Planar.Base → X →L[ℝ] ℝ) (z : Planar.Base) (w : Word (0+1)) :
    Sharp.Frame.components b 0 1 (FixedFace.covector f z) w = f z (b (w 0)) := by
  rw [words_form]
  exact FixedFace.form_covector (z := z) f _

theorem words_bilinear (f : Planar.Base → Chart.Form X) (z : Planar.Base) (w : Word (0+2)) :
    Sharp.Frame.components b 0 2 (FixedFace.bilinear f z) w = f z (b (w 0)) (b (w 1)) := by
  rw [words_form]
  exact FixedFace.form_bilinear (z := z) f _

end Words

/-- The Lebesgue norm of the length of a tensor for the metric and its area. -/
def areaNorm {K : ℝ} {a b : ℕ} (P : Comparable K) (q : ℝ≥0∞) (F : X → Tensor X a b) : ℝ≥0∞ :=
  eLpNorm (fun y => Tensor.metricNorm (P.riemannian.flat y) (F y)) q P.μ

theorem area_list {K : ℝ} {a b : ℕ} (P : Comparable K) (q : ℝ≥0∞) (F : X → Tensor X a b) :
    areaNorm P q F = eLpNorm ((Root.leaf P).list F) q P.μ := by
  rw [areaNorm,← eLpNorm_norm ((Root.leaf P).list F)]
  congr 1
  funext y
  exact (Root.leaf P).length_eq y (F y)

namespace Family
variable {ι : Type*} (F : Family ι)

/-- The leaf of a section with the frame of the inverse square root. -/
abbrev leaf (i : ι) := Root.leaf (F.P i)

theorem list_scalar (i : ι) (f : Ambient → ℝ) (y : X) (w : Word (0+0)) :
    (F.leaf i).list ((F.S i).scalar f) y w = f (F.Y i y) := words_scalar _ _ _

theorem list_covector (i : ι) (α : Ambient → Ambient →L[ℝ] ℝ) (y : X) (w : Word (0+1)) :
    (F.leaf i).list ((F.S i).covector α) y w =
      α (F.Y i y) ((F.S i).tangent (F.C i).g (w 0) y) := by
  rw [(F.S i).tangent_eq,F.frame_eq i]
  exact words_covector (Root.frame (F.P i) y)
    (fun z => (α ((F.S i).X z.2)).comp (fderiv ℝ (F.S i).X z.2)) (0,y) w

theorem list_bilinear (i : ι) (T : Ambient → Chart.Form Ambient) (y : X) (w : Word (0+2)) :
    (F.leaf i).list ((F.S i).bilinear T) y w =
      T (F.Y i y) ((F.S i).tangent (F.C i).g (w 0) y) ((F.S i).tangent (F.C i).g (w 1) y) := by
  rw [(F.S i).tangent_eq,(F.S i).tangent_eq,F.frame_eq i,F.frame_eq i]
  exact words_bilinear (Root.frame (F.P i) y)
    (fun z => pull (T ((F.S i).X z.2)) (fderiv ℝ (F.S i).X z.2)) (0,y) w

/-- All components of a family of tensors have order one half. -/
def HalfTensor {q : ℕ} (G : ∀ _ : ι, Bootstrap.Field q) : Prop :=
  ∀ w : Word (0+q), Half F.η (fun i y => (F.leaf i).list (G i) y w)

theorem tensor_scalar {f : ι → Ambient → ℝ} (h : Half F.η (fun i y => f i (F.Y i y))) :
    F.HalfTensor fun i => (F.S i).scalar (f i) :=
  fun w => h.congr fun i y => F.list_scalar i (f i) y w

theorem tensor_covector {α : ι → Ambient → Ambient →L[ℝ] ℝ}
    (h : Half F.η (fun i y => α i (F.Y i y))) :
    F.HalfTensor fun i => (F.S i).covector (α i) :=
  fun w => (h.apply' (F.tame_tangent (w 0)).coef).congr fun i y => F.list_covector i (α i) y w

theorem tensor_bilinear {T : ι → Ambient → Chart.Form Ambient}
    (h : Half F.η (fun i y => T i (F.Y i y))) :
    F.HalfTensor fun i => (F.S i).bilinear (T i) :=
  fun w => ((h.apply' (F.tame_tangent (w 0)).coef).apply' (F.tame_tangent (w 1)).coef).congr
    fun i y => F.list_bilinear i (T i) y w

variable {F} {q : ℕ} {G : ∀ _ : ι, Bootstrap.Field q}

theorem HalfTensor.sizes (h : F.HalfTensor G) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i a, 0 ≤ a → a ≤ 1/2 →
    fourierSize a ((F.leaf i).list (G i)) ≤ ENNReal.ofReal (B * F.η i) := by
  choose B hB hb using fun w => (h w).bound (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨∑ w, B w,Finset.sum_nonneg fun w _ => hB w,fun i a ha hh => ?_⟩
  have hl := array_weak ha hh (t := fun w y => (F.leaf i).list (G i) y w) (fun w => hb w i)
  rw [Finset.sum_mul]
  exact hl

variable (F) in
/-- The norms of the leaf on every section are controlled by the Fourier norms of the components
in the frame of the inverse square root. -/
theorem leaf_norms (C : Cutoff) (p : Profiles) (q : ℕ) :
    (∀ s ∈ Ioo (0:ℝ) 1, ∃ A : ℝ, 0 < A ∧ ∀ i (G : Bootstrap.Field q),
      Planar.fractional (F.leaf i) s G ≤
        ENNReal.ofReal A * fourierSize s ((F.leaf i).list G)) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i (G : Bootstrap.Field q), heatBlocks p (F.leaf i) G ≤
      ENNReal.ofReal A * fourierBlocks C ((F.leaf i).list G) := by
  obtain ⟨C₀,hC₀,hs⟩ := half_slopes F.half_gamma
  obtain ⟨h₁,A,hA,h₂⟩ := norm_comparison C p (2+C₀) 0 q
  let P (i : ι) := enlarge (F.P i) (show 2 ≤ 2+C₀ by linarith)
  have hP (i : ι) : listSize (1/2) (slopes (P i).matrix) ≤ ENNReal.ofReal (2+C₀) := by
    have hη : F.η i ≤ 1 := (F.size_le i).trans (by norm_num)
    exact (hs i).trans (ENNReal.ofReal_le_ofReal (by nlinarith [F.nonneg i]))
  refine ⟨fun s hs' => ?_,A,hA,fun i G => ?_⟩
  · obtain ⟨A',hA',h₃⟩ := h₁ s hs'
    refine ⟨A',hA',fun i G => ?_⟩
    rw [← same_graph (Root.leaf (P i)) (F.leaf i) rfl rfl G s]
    exact (h₃ (P i) (hP i) G).2
  · rw [← same_heat p (Root.leaf (P i)) (F.leaf i) rfl rfl G]
    exact (h₂ (P i) (hP i) G).2

theorem HalfTensor.fractional (h : F.HalfTensor G) (C : Cutoff) (p : Profiles) {s : ℝ}
    (hs : 0 < s) (hh : s ≤ 1/2) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
      Planar.fractional (F.leaf i) s (G i) ≤ ENNReal.ofReal (A * F.η i) := by
  obtain ⟨B,hB,hb⟩ := h.sizes
  obtain ⟨A,hA,ha⟩ := (F.leaf_norms C p q).1 s ⟨hs,hh.trans_lt (by norm_num)⟩
  refine ⟨A*B,mul_nonneg hA.le hB,fun i => (ha i (G i)).trans ?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul hA.le]
  exact mul_le_mul_right (hb i s hs.le hh) _

theorem HalfTensor.mem (h : F.HalfTensor G) (i : ι) : MemLp ((F.leaf i).list (G i)) 2 volume := by
  obtain ⟨B,hB,hb⟩ := h.sizes
  exact size_mem ((hb i 0 le_rfl (by norm_num)).trans_lt ENNReal.ofReal_lt_top)

theorem HalfTensor.fourier (h : F.HalfTensor G) (C : Cutoff) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, fourierBlocks C ((F.leaf i).list (G i)) ≤
      ENNReal.ofReal (A * F.η i) := by
  obtain ⟨B,hB,hb⟩ := h.sizes
  have hc : 0 ≤ Massive.Arrays.bulkCost (1/2) := mul_nonneg (by positivity)
    (inv_nonneg.mpr (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))))
  refine ⟨Massive.Arrays.bulkCost (1/2) * B,mul_nonneg hc hB,fun i => ?_⟩
  refine (blocks_half C (h.mem i)).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (hb i (1/2) (by norm_num) le_rfl) _

theorem HalfTensor.lebesgue (h : F.HalfTensor G) : ∃ S : ℝ, 0 ≤ S ∧ ∀ i,
    eLpNorm ((F.leaf i).list (G i)) 2 volume ≤ ENNReal.ofReal (S * F.η i) ∧
    eLpNorm ((F.leaf i).list (G i)) 4 volume ≤ ENNReal.ofReal (S * F.η i) :=
  entries_half F.nonneg (t := fun i => (F.leaf i).list (G i)) h

theorem area_le {K : ℝ} {a b : ℕ} (P : Comparable K) (r : ℝ≥0∞) (H : X → Tensor X a b) {B : ℝ}
    (h : eLpNorm ((Root.leaf P).list H) r volume ≤ ENNReal.ofReal B) :
    areaNorm P r H ≤ ENNReal.ofReal (K ^ (1/r.toReal) * B) := by
  have hK : 0 ≤ K ^ (1/r.toReal) := Real.rpow_nonneg P.pos.le _
  rw [ENNReal.ofReal_mul hK]
  exact (area_list P r H).trans_le ((Sharp.Frame.leaf_norm P _ r).1.trans (mul_le_mul_right h _))

theorem HalfTensor.area (h : F.HalfTensor G) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    areaNorm (F.P i) 2 (G i) ≤ ENNReal.ofReal (A * F.η i) ∧
    areaNorm (F.P i) 4 (G i) ≤ ENNReal.ofReal (A * F.η i) := by
  obtain ⟨S,hS,hs⟩ := h.lebesgue
  have hp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (2:ℝ) ^ t ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht').trans_eq (Real.rpow_one 2)
  refine ⟨2*S,by positivity,fun i => ⟨?_,?_⟩⟩
  · refine (area_le (F.P i) 2 (G i) (hs i).1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp (by positivity) (by norm_num))
      (mul_nonneg hS (F.nonneg i))
  · refine (area_le (F.P i) 4 (G i) (hs i).2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp (by positivity) (by norm_num))
      (mul_nonneg hS (F.nonneg i))

theorem HalfTensor.heat (h : F.HalfTensor G) (C : Cutoff) (p : Profiles) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    heatBlocks p (F.leaf i) (G i) ≤ ENNReal.ofReal (A * F.η i) := by
  obtain ⟨A,hA,ha⟩ := (F.leaf_norms C p q).2
  obtain ⟨B,hB,hb⟩ := h.fourier C
  refine ⟨A*B,mul_nonneg hA.le hB,fun i => (ha i (G i)).trans ?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul hA.le]
  exact mul_le_mul_right (hb i) _

end Family
end Curvature.Optical.InitialCap
