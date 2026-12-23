import Curvature.Connection.Cartan.Bracket
import Curvature.ProductSlab.ArraySix
import Curvature.ProductSlab.HessianBounds
import Curvature.ProductSlab.Mixed
import Curvature.ProductSlab.Norms

/-!
# Frame brackets on a slice and in mixed norms

Lemma `st:fd156-1:bracket`. The bracket `[T,e_i]φ = a_i Tφ + ∑ (k_ij + q_ji) e_j φ` is a sum of
three products of coefficients with first derivatives. Hölder with exponents `(3,6,2)` and
`(6,3,2)`, the interpolation of the third norm between the second and the sixth and the Sobolev
inequality on the slice give the bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test connection spatialConnectionSq)
open Connection (upperSquares)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) {f : M → ℝ} (p : M)

/-- The bracket array `([T,e_i]f)_i`. -/
def bracketArray (f : M → ℝ) (p : M) (i : Fin 3) : ℝ :=
  C.T (fun q => C.d f q i) p - C.d (C.T f) p i

/-- The length `|[T,d]f|`. -/
def bracketLen (f : M → ℝ) (p : M) : ℝ := √(∑ i, bracketArray C f p i ^ 2)

theorem bracket_eq (hf : SmoothScalar I f) (i : Fin 3) : bracketArray C f p i =
    C.a i p * C.T f p + ∑ j, (C.k i j p + C.q p j i) * C.d f p j := by
  have h := frame_commutator C hf 0 i.succ p
  rw [Fin.sum_univ_succ,(C.temporal_structure i p).1] at h
  simp only [(C.temporal_structure i p).2] at h
  exact h

theorem leafK_length_le : √(∑ i, ∑ j, C.k i j p ^ 2) ≤ spatialLen C p := by
  refine Real.sqrt_le_sqrt ?_
  rw [spatialConnectionSq_split]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => upperSum_nonneg _)

theorem temporal_rotation_le : √(upperSum (C.q p)) ≤ temporalLen C p := by
  refine Real.sqrt_le_sqrt ?_
  rw [temporalConnectionSq_split]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem lapse_length_le : lapseLen C p ≤ temporalLen C p := by
  refine Real.sqrt_le_sqrt ?_
  rw [temporalConnectionSq_split]
  exact le_add_of_nonneg_right (upperSum_nonneg _)

/-- A matrix applied to a vector, in square sum lengths. -/
theorem matrix_action {ι κ : Type*} [Fintype ι] [Fintype κ] (B : ι → κ → ℝ) (v : κ → ℝ) :
    √(∑ i, (∑ j, B i j * v j) ^ 2) ≤ √(∑ i, ∑ j, B i j ^ 2) * √(∑ j, v j ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The contraction of the spatial bracket coefficients with a vector. -/
theorem coefficient_action (v : Fin 3 → ℝ) :
    √(∑ i, (∑ j, (C.k i j p + C.q p j i) * v j) ^ 2) ≤
      (spatialLen C p + temporalLen C p) * √(∑ j, v j ^ 2) := by
  have hq : (C.q p).transpose = -C.q p := rotation_skew C (C.e 0 p)
  have h₁ : √(∑ i, (∑ j, C.q p j i * v j) ^ 2) ≤ temporalLen C p * √(∑ j, v j ^ 2) := by
    refine (Real.sqrt_le_sqrt (skew_action hq v)).trans ?_
    rw [Real.sqrt_mul (upperSum_nonneg _)]
    exact mul_le_mul_of_nonneg_right (temporal_rotation_le C p) (Real.sqrt_nonneg _)
  simp only [add_mul,Finset.sum_add_distrib]
  refine (length_add_le _ _).trans (add_le_add ((matrix_action _ _).trans ?_) h₁)
  exact mul_le_mul_of_nonneg_right (leafK_length_le C p) (Real.sqrt_nonneg _)

/-- The pointwise bound of the bracket. -/
theorem bracket_length (hf : SmoothScalar I f) : bracketLen C f p ≤
    lapseLen C p * timeLen C f p + (spatialLen C p + temporalLen C p) * gradLen C f p := by
  simp only [bracketLen,bracket_eq C p hf]
  refine (length_add_le _ _).trans (add_le_add (le_of_eq ?_) (coefficient_action C p _))
  simp only [mul_comm (C.a _ p)]
  rw [length_smul,mul_comm]
  rfl

/-- The length of `T(df)` in terms of `d(Tf)` and the bracket. -/
theorem mixed_length : mixedLen C f p ≤ gradLen C (C.T f) p + bracketLen C f p := by
  refine le_trans (le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)))
    (length_add_le (C.d (C.T f) p) (bracketArray C f p))
  rw [bracketArray,add_sub_cancel]

theorem bracketLen_nonneg : 0 ≤ bracketLen C f p := Real.sqrt_nonneg _

theorem bracketLen_continuous (hf : SmoothScalar I f) : Continuous (bracketLen C f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    ((scalar_continuous (smooth_T C (smooth_d C hf i))).sub
      (scalar_continuous (smooth_d C (smooth_T C hf) i))).pow 2)

end Pointwise

/-- The restriction to a slice of a function with compact support. -/
theorem slice_support {J : Time.Domain} {F : J × Space → ℝ} (hF : HasCompactSupport F) (t : J) :
    HasCompactSupport fun x => F (t,x) :=
  .intro (hF.isCompact.image continuous_snd) fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(t,x),h,rfl⟩

theorem inverse_three_six : (2:ℝ≥0∞)⁻¹ = 3⁻¹ + 6⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  norm_num [ENNReal.toReal_add]

namespace Framed

variable {S : ℝ} {D : Framed S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- Hölder on one slice. -/
theorem slice_product {p q : ℝ≥0∞} {u v : W.J × Space → ℝ} (hu : Continuous u)
    (hv : Continuous v) (he : 2⁻¹ = p⁻¹ + q⁻¹) (t : W.J) :
    D.norm W 2 (fun z => u z * v z) t ≤ D.norm W p u t * D.norm W q v t :=
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  Background.holder he (hu.comp hr).aestronglyMeasurable (hv.comp hr).aestronglyMeasurable

/-- The triangle inequality on one slice for nonnegative lengths. -/
theorem slice_add {p : ℝ≥0∞} (hp : 1 ≤ p) {u v w : W.J × Space → ℝ} (hv : Continuous v)
    (hw : Continuous w) (h₀ : ∀ z, 0 ≤ u z) (h : ∀ z, u z ≤ v z + w z) (t : W.J) :
    D.norm W p u t ≤ D.norm W p v t + D.norm W p w t := by
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  refine (eLpNorm_mono_real fun x => ?_).trans (eLpNorm_add_le (hv.comp hr).aestronglyMeasurable
    (hw.comp hr).aestronglyMeasurable hp)
  rw [Real.norm_of_nonneg (h₀ _)]
  exact h _

/-- The third norm of the gradient is at most the sum of the second and the sixth. -/
theorem gradLen_three (hf : SmoothScalar A f) (t : W.J) :
    D.norm W 3 (gradLen (D.setting W) f) t ≤
      D.norm W 2 (gradLen (D.setting W) f) t + D.norm W 6 (gradLen (D.setting W) f) t := by
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  exact (norm_between ((gradLen_continuous (D.setting W) hf).comp hr).norm.measurable
    (by norm_num) (by norm_num)).trans (max_le_add_of_nonneg bot_le bot_le)

/-- The scalar inequality on a slice of the product. -/
theorem Sobolev.scalar_slice (hS : D.Sobolev W K) {h : W.J × Space → ℝ} (hh : SmoothScalar A h)
    {t : W.J} (hc : HasCompactSupport fun x => h (t,x)) :
    D.norm W 6 h t ≤ ENNReal.ofReal K * D.norm W 2 (gradLen (D.setting W) h) t := by
  have H := hS.scalar t _ (slice_contDiff hh t) hc
  simp only [← D.gradLen_slice W hh] at H
  exact H

theorem normal_norm (p : ℝ≥0∞) (t : W.J) :
    D.norm W p (timeLen (D.setting W) f) t = D.norm W p ((D.setting W).T f) t :=
  eLpNorm_norm fun x => (D.setting W).T f (t,x)

/-- The sixth norm of `Tf` for a test. -/
theorem Sobolev.normal_six (hS : D.Sobolev W K) (hf : Test A f) (t : W.J) :
    D.norm W 6 (timeLen (D.setting W) f) t ≤
      ENNReal.ofReal K * D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) t := by
  have hc : HasCompactSupport ((D.setting W).T f) := (Atoms.test_derivative (D.setting W) hf 0).2
  rw [normal_norm]
  exact hS.scalar_slice (smooth_T (D.setting W) hf.smooth) (slice_support hc t)

/-- The first claim of the lemma, on every slice. -/
theorem bracket_slice (hc : D.Coefficients W b) (hf : SmoothScalar A f) (t : W.J) :
    D.norm W 2 (bracketLen (D.setting W) f) t ≤
      ENNReal.ofReal b * D.norm W 6 (timeLen (D.setting W) f) t +
        2 * ENNReal.ofReal b * D.norm W 3 (gradLen (D.setting W) f) t := by
  have cA := spatialLen_continuous (D.setting W)
  have c₀ := temporalLen_continuous (D.setting W)
  have ca := lapseLen_continuous (D.setting W)
  have cg := gradLen_continuous (D.setting W) hf
  have cT := timeLen_continuous (D.setting W) hf
  obtain ⟨-,-,hA,-,-,h₀,-,ha,-⟩ := hc.slices.1 t
  have h₆₃ : (2:ℝ≥0∞)⁻¹ = 6⁻¹ + 3⁻¹ := inverse_three_six.trans (add_comm _ _)
  refine (slice_add one_le_two (ca.mul cT) ((cA.add c₀).mul cg)
    (fun z => bracketLen_nonneg _ _) (fun z => bracket_length _ z hf) t).trans ?_
  refine add_le_add ((slice_product ca cT inverse_three_six t).trans (mul_le_mul_left ha _)) ?_
  refine (slice_product (cA.add c₀) cg h₆₃ t).trans (mul_le_mul_left ?_ _)
  refine (slice_add (by norm_num) cA c₀ (fun z => add_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)) (fun z => le_rfl) t).trans ((add_le_add hA h₀).trans_eq ?_)
  rw [two_mul]

/-- The bracket on a slice in terms of the second order norms at the same time. -/
theorem bracket_sobolev (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K)
    (hf : Test A f) (t : W.J) {R : ℝ≥0∞}
    (hR : D.norm W 6 (gradLen (D.setting W) f) t ≤ ENNReal.ofReal K * R) :
    D.norm W 2 (bracketLen (D.setting W) f) t ≤ ENNReal.ofReal (3 * K * b) *
      (R + D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) t +
        D.norm W 2 (gradLen (D.setting W) f) t) := by
  have h := bracket_slice hc hf.smooth t
  have h₆ := hS.normal_six hf t
  have h₃ := (gradLen_three hf.smooth t).trans (add_le_add_right hR _)
  set τ := D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) t
  set g := D.norm W 2 (gradLen (D.setting W) f) t
  have hK' : 1 ≤ ENNReal.ofReal K := ENNReal.one_le_ofReal.mpr hK
  have he : ENNReal.ofReal (3 * K * b) = 3 * ENNReal.ofReal K * ENNReal.ofReal b := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  set κ := ENNReal.ofReal K
  set γ := ENNReal.ofReal b
  calc _ ≤ γ * (κ * τ) + 2 * γ * (g + κ * R) :=
        h.trans (add_le_add (mul_le_mul_right h₆ _) (mul_le_mul_right h₃ _))
    _ ≤ γ * (κ * τ) + 2 * γ * (κ * g + κ * R) := by
        gcongr
        exact le_mul_of_one_le_left' hK'
    _ ≤ (γ * (κ * τ) + 2 * γ * (κ * g + κ * R)) + κ * γ * (2 * τ + g + R) := le_self_add
    _ = _ := by rw [he]; ring

end Framed

namespace Data

variable {S : ℝ} {D : Data S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- The slice part and the face part of the norm Y of a real test. -/
theorem slices_le_Y (f : W.J × Space → ℝ) (t : W.J) : D.norm W 2 (secondLen (D.setting W) f) t +
    D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) t ≤ D.Y W f := by
  have h := le_iSup (fun t => D.secondNorm W f t + D.gradTimeNorm W f t) t
  simp only [Framed.secondNorm,Framed.gradTimeNorm,herm_secondLen_real,herm_gradT_real] at h
  refine h.trans ?_
  simp only [Data.Y,Framed.secondNorm,Framed.gradTimeNorm,herm_secondLen_real,herm_gradT_real]
  exact le_self_add

theorem face_le_Y (f : W.J × Space → ℝ) (H : Face D W) :
    H.norm 2 (H.screenArray f) + H.norm 2 (H.rayArray f) ≤ D.Y W f := by
  have h := le_iSup (fun H : Face D W => H.derivNorm f) H
  simp only [Face.derivNorm,Face.herm_screen_real,Face.herm_ray_real] at h
  refine h.trans ?_
  simp only [Data.Y,Face.derivNorm,Face.herm_screen_real,Face.herm_ray_real]
  exact le_add_self

theorem slice_le_Z (f : W.J × Space → ℝ) (t : W.J) :
    D.norm W 2 (gradLen (D.setting W) f) t ≤ D.Z W f := by
  have h := le_iSup (D.gradNorm W f) t
  rwa [Framed.gradNorm,herm_gradLen_real] at h

/-- The sixth norms of the first derivatives of a test. -/
theorem six_le_Y (hS : D.Sobolev W K) (hf : Test A f) (t : W.J) :
    D.norm W 6 (gradLen (D.setting W) f) t + D.norm W 6 (timeLen (D.setting W) f) t ≤
      ENNReal.ofReal K * D.Y W f := by
  refine (add_le_add (hS.gradient_second hf.smooth (test_slice hf t))
    (hS.normal_six hf t)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_right (slices_le_Y f t) _

/-- **Lemma** `st:fd156-1:bracket`. The frame brackets of a real test on every slice, at a cap in
terms of the data and in mixed norms. -/
theorem bracket (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K) (hf : Test A f) :
    (∀ t, D.norm W 2 (bracketLen (D.setting W) f) t ≤
      ENNReal.ofReal b * D.norm W 6 (timeLen (D.setting W) f) t +
        2 * ENNReal.ofReal b * D.norm W 3 (gradLen (D.setting W) f) t) ∧
    (∀ s, D.norm W 2 (bracketLen (D.setting W) f) s ≤
      ENNReal.ofReal (3 * K * b) * (D.D₂ W f s + D.Z₀ W f s)) ∧
    (⨆ t, D.norm W 2 (bracketLen (D.setting W) f) t) ≤
      ENNReal.ofReal (3 * K * b) * (D.Y W f + D.Z W f) ∧
    D.mixed W ⊤ 2 (mixedLen (D.setting W) f) ≤
      D.Y W f + ENNReal.ofReal (3 * K * b) * (D.Y W f + D.Z W f) := by
  have h₃ (t : W.J) : D.norm W 2 (bracketLen (D.setting W) f) t ≤
      ENNReal.ofReal (3 * K * b) * (D.Y W f + D.Z W f) :=
    (Framed.bracket_sobolev hS hc hK hf t
      (hS.gradient_second hf.smooth (test_slice hf t))).trans
        (mul_le_mul_right (add_le_add (slices_le_Y f t) (slice_le_Z f t)) _)
  refine ⟨Framed.bracket_slice hc hf.smooth,fun s => ?_,iSup_le h₃,?_⟩
  · have h := Framed.bracket_sobolev hS hc hK hf s
      (hS.gradient_hessian hf.smooth (test_slice hf s))
    rwa [Framed.D₂,Framed.Z₀,Framed.hessNorm,Framed.gradTimeNorm,Framed.gradNorm,
      herm_hessLen_real,herm_gradT_real,herm_gradLen_real]
  · refine Framed.timeNorm_le D.le_one fun t => ?_
    refine (Framed.slice_add one_le_two
      (gradLen_continuous (D.setting W) (smooth_T (D.setting W) hf.smooth))
      (bracketLen_continuous (D.setting W) hf.smooth) (fun z => mixedLen_nonneg _ _ _)
      (fun z => mixed_length _ _) t).trans (add_le_add ?_ (h₃ t))
    exact le_add_self.trans (slices_le_Y f t)

end Data
end Curvature.ProductSlab
