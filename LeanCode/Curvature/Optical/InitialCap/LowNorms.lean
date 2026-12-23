import Curvature.Einstein.EuclideanNorms.Low
import Curvature.Initial.Annulus.Defects.Size
import Curvature.Initial.Cap.Low
import Curvature.Initial.SelectedCartesian.Second
import Curvature.WaveAtlas.Spatial

/-!
# Scalar low norms of a smooth pair

For `st:a16-optical-cap:lapse` and `st:fd096-3:expansion`. The integer norms
of the metric gradient and the second form bound the Fourier H¹ norm and the
Lebesgue norms of every entry. Summing the entries gives the bounds on the
arrays without an inner product on the matrices.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat)
open DiagonalCaps (H1real)
open Sobolev (classicalGradient axis)
open Weighted (unweightedNorm euclideanConstant)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ambient → E} {a b B : ℝ}

theorem low_two (hB : unweightedNorm ⊤ 1 f ≤ ENNReal.ofReal B) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal B := by
  rw [← Weighted.vol_top]
  exact (Weighted.value_le_unweightedNorm _ _ _).trans hB

theorem low_gradient_two [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f)
    (hB : unweightedNorm ⊤ 1 f ≤ ENNReal.ofReal B) :
    eLpNorm (classicalGradient f) 2 volume ≤ ENNReal.ofReal (2*B) := by
  rw [← Weighted.vol_top,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact (Weighted.value_le_unweightedNorm _ 0 _).trans
    ((WaveAtlas.Spatial.gradient (U := ⊤) hf.contDiffOn 0).trans (mul_le_mul_right hB 2))

/-- The Fourier H¹ norm and the higher Lebesgue norms of a scalar function. -/
theorem scalar_norms {t : Ambient → ℝ} (ht : ContDiff ℝ ∞ t) (hp : 0 ≤ a) (hq : 0 ≤ b)
    (ha : eLpNorm t 2 volume ≤ ENNReal.ofReal a)
    (hb : eLpNorm (classicalGradient t) 2 volume ≤ ENNReal.ofReal b) :
    H1real t ≤ ENNReal.ofReal (a+b) ∧
    eLpNorm t 6 volume ≤ ENNReal.ofReal (euclideanConstant.toReal * (a+b)) ∧
    eLpNorm t 3 volume ≤ ENNReal.ofReal (euclideanConstant.toReal * (a+b)) := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal Weighted.euclideanConstant_finite.ne,ENNReal.ofReal_add hp hq]
  have hn : unweightedNorm ⊤ 1 t ≤ ENNReal.ofReal a + ENNReal.ofReal b := by
    refine (WaveAtlas.Spatial.value (U := ⊤) ht.contDiffOn 0).trans (add_le_add ?_ ?_)
    · rwa [Weighted.vol_top]
    · exact (SelectedCartesian.order_zero _).trans hb
  have hs : Weighted.MemSobolev ⊤ 1 t :=
    ⟨Weighted.classical_localSobolev (ht.of_le (by simp)).contDiffOn,
      hn.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)⟩
  exact ⟨SelectedCartesian.h1 (ht.of_le (by simp)) ha hb,
    hs.six_three.1.trans (mul_le_mul_right hn _),hs.six_three.2.trans (mul_le_mul_right hn _)⟩

/-- All scalar norms for an entry of a smooth array. -/
theorem entry_norms [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (hp : 0 ≤ B)
    (hB : unweightedNorm ⊤ 1 f ≤ ENNReal.ofReal B)
    {t : Ambient → ℝ} (L : E →L[ℝ] ℝ) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (ht : ∀ x, t x = L (f x)) :
    H1real t ≤ ENNReal.ofReal (B+2*B) ∧
    eLpNorm t 6 volume ≤ ENNReal.ofReal (euclideanConstant.toReal * (B+2*B)) ∧
    eLpNorm t 3 volume ≤ ENNReal.ofReal (euclideanConstant.toReal * (B+2*B)) := by
  obtain rfl : t = fun x => L (f x) := funext ht
  have hd (x : Ambient) : ‖classicalGradient (fun x => L (f x)) x‖ ≤ ‖classicalGradient f x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have he := (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change ‖fderiv ℝ (⇑L ∘ f) x (axis i)‖ ≤ ‖fderiv ℝ f x (axis i)‖
    rw [he]
    exact hL _
  exact scalar_norms (L.contDiff.comp hf) hp (by positivity)
    ((eLpNorm_mono fun x => hL (f x)).trans (low_two hB))
    ((eLpNorm_mono hd).trans (low_gradient_two hf hB))

omit [NormedSpace ℝ E] in
theorem sum_norm {κ : Type*} [Fintype κ] {t : κ → Ambient → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (ht : ∀ k, Continuous (t k)) (h : ∀ x, ‖f x‖ ≤ ∑ k, ‖t k x‖)
    (hn : ∀ k, eLpNorm (t k) q volume ≤ ENNReal.ofReal b) :
    eLpNorm f q volume ≤ ENNReal.ofReal (Fintype.card κ * b) := by
  refine (eLpNorm_mono_real h).trans ?_
  have hs := eLpNorm_sum_le (μ := volume) (p := q) (s := Finset.univ)
    (f := fun k x => ‖t k x‖) (fun k _ => (ht k).norm.aestronglyMeasurable) hq
  rw [show (∑ k, fun x => ‖t k x‖) = fun x => ∑ k, ‖t k x‖ from
    funext fun x => Finset.sum_apply _ _ _] at hs
  refine hs.trans ((Finset.sum_le_sum fun k _ => (eLpNorm_norm _).trans_le (hn k)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end Smooth

/-- One entry of a matrix as a functional. -/
def entryL (j k : Fin 3) : Mat 3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun A := A j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

theorem entry_le (A : Mat 3) (j k : Fin 3) : ‖entryL j k A‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frobenius_norm_sq]
  change ‖A j k‖^2 ≤ _
  rw [Real.norm_eq_abs,sq_abs]
  exact (Finset.single_le_sum (f := fun k => A j k^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun j => ∑ k, A j k^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem entry_sum (A : Mat 3) : ‖A‖ ≤ ∑ k : Fin 3 × Fin 3, ‖A k.1 k.2‖ := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun q : Fin 3 × Fin 3 => ‖A q.1 q.2‖) fun _ _ => norm_nonneg _
  refine le_trans (le_of_eq ?_) hh
  rw [frobenius_norm_sq,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]

variable {h l : Field} {b : ℝ}

/-- One entry of a matrix gradient as a functional. -/
def slotL (i j k : Fin 3) : Sobolev.Gradient 3 (Mat 3) →L[ℝ] ℝ :=
  (entryL j k).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Mat 3) i)

theorem slotL_apply (i j k : Fin 3) (v : Sobolev.Gradient 3 (Mat 3)) :
    slotL i j k v = v i j k := rfl

theorem slotL_le (i j k : Fin 3) (v : Sobolev.Gradient 3 (Mat 3)) : ‖slotL i j k v‖ ≤ ‖v‖ :=
  (entry_le _ j k).trans (PiLp.norm_apply_le v i)

theorem gradient_entries (hh : ContDiff ℝ ∞ h) (hb : 0 ≤ b)
    (hg : unweightedNorm ⊤ 1 (classicalGradient h) ≤ ENNReal.ofReal b) (i j k : Fin 3) :
    H1real (fun x => fderiv ℝ h x (axis i) j k) ≤ ENNReal.ofReal (b+2*b) ∧
    eLpNorm (fun x => fderiv ℝ h x (axis i) j k) 6 volume ≤
      ENNReal.ofReal (euclideanConstant.toReal * (b+2*b)) ∧
    eLpNorm (fun x => fderiv ℝ h x (axis i) j k) 3 volume ≤
      ENNReal.ofReal (euclideanConstant.toReal * (b+2*b)) := by
  have hs := entry_norms (E := Sobolev.Gradient 3 (Mat 3)) (f := classicalGradient h)
    (Cap.gradient_smooth hh) hb hg (t := fun x => fderiv ℝ h x (axis i) j k) (slotL i j k)
    (slotL_le i j k)
  exact hs fun x => slotL_apply i j k (classicalGradient h x)

theorem tensor_entries (hl : ContDiff ℝ ∞ l) (hb : 0 ≤ b)
    (hk : unweightedNorm ⊤ 1 l ≤ ENNReal.ofReal b) (j k : Fin 3) :
    H1real (fun x => l x j k) ≤ ENNReal.ofReal (b+2*b) ∧
    eLpNorm (fun x => l x j k) 6 volume ≤
      ENNReal.ofReal (euclideanConstant.toReal * (b+2*b)) ∧
    eLpNorm (fun x => l x j k) 3 volume ≤
      ENNReal.ofReal (euclideanConstant.toReal * (b+2*b)) :=
  entry_norms hl hb hk (entryL j k) (fun v => entry_le v j k) fun _ => rfl

theorem gradient_three (hh : ContDiff ℝ ∞ h) (hb : 0 ≤ b)
    (hg : unweightedNorm ⊤ 1 (classicalGradient h) ≤ ENNReal.ofReal b) :
    eLpNorm (classicalGradient h) 3 volume ≤
      ENNReal.ofReal (27*(euclideanConstant.toReal * (b+2*b))) := by
  refine (sum_norm (κ := Fin 3 × Fin 3 × Fin 3) (b := euclideanConstant.toReal * (b+2*b))
    (t := fun k x => fderiv ℝ h x (axis k.1) k.2.1 k.2.2) (by norm_num) (fun k => ?_)
    (fun x => ?_) fun k => (gradient_entries hh hb hg k.1 k.2.1 k.2.2).2.2).trans_eq (by norm_num)
  · exact (entryL k.2.1 k.2.2).continuous.comp
      ((hh.continuous_fderiv (by simp)).clm_apply continuous_const)
  · have hs : ‖classicalGradient h x‖ ≤ ∑ i, ‖fderiv ℝ h x (axis i)‖ := by
      apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
      rw [Sobolev.gradient_norm_sq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    rw [Fintype.sum_prod_type]
    exact hs.trans (Finset.sum_le_sum fun i _ => entry_sum _)

theorem tensor_six (hl : ContDiff ℝ ∞ l) (hb : 0 ≤ b)
    (hk : unweightedNorm ⊤ 1 l ≤ ENNReal.ofReal b) :
    eLpNorm l 6 volume ≤ ENNReal.ofReal (9*(euclideanConstant.toReal * (b+2*b))) := by
  refine (sum_norm (κ := Fin 3 × Fin 3) (b := euclideanConstant.toReal * (b+2*b))
    (t := fun k x => l x k.1 k.2) (by norm_num) (fun k => ?_) (fun x => entry_sum _)
      fun k => (tensor_entries hl hb hk k.1 k.2).2.1).trans_eq (by norm_num)
  exact (entryL k.1 k.2).continuous.comp hl.continuous

theorem low_bounds (hh : ContDiff ℝ ∞ h) (hl : ContDiff ℝ ∞ l) (hb : 0 ≤ b)
    (H : Cap.low h l ≤ ENNReal.ofReal b) : (∀ x, ‖h x - 1‖ ≤ b) ∧
    (∀ i j k, H1real (fun x => fderiv ℝ h x (axis i) j k) ≤ ENNReal.ofReal (b+2*b)) ∧
    (∀ j k, H1real (fun x => l x j k) ≤ ENNReal.ofReal (b+2*b)) ∧
    eLpNorm (classicalGradient h) 3 volume ≤
      ENNReal.ofReal (27*(euclideanConstant.toReal * (b+2*b))) ∧
    eLpNorm l 2 volume ≤ ENNReal.ofReal b ∧
    eLpNorm l 6 volume ≤ ENNReal.ofReal (9*(euclideanConstant.toReal * (b+2*b))) := by
  rw [Cap.low,Annulus.Defects.sup_completed hh,Cap.integer_global (Cap.gradient_smooth hh),
    Cap.integer_global hl] at H
  have hg := (le_add_self.trans le_self_add).trans H
  have hk := le_add_self.trans H
  have h₀ := (le_self_add.trans le_self_add).trans H
  refine ⟨fun x => ?_,fun i j k => (gradient_entries hh hb hg i j k).1,
    fun j k => (tensor_entries hl hb hk j k).1,gradient_three hh hb hg,low_two hk,
    tensor_six hl hb hk⟩
  have hc : Continuous fun y => h y - 1 := hh.continuous.sub continuous_const
  rw [Annulus.Preparation.sup,← Sobolev.continuous_sup_eq_eLpNorm hc] at h₀
  have hx := (le_iSup (fun y => ‖h y - 1‖ₑ) x).trans h₀
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hx

end Curvature.Optical.InitialCap
