import Curvature.Coulomb.InitialFrame.Rotation
import Curvature.Coulomb.Restart.NormalizedFrame
import Curvature.Coulomb.Restart.Overlap.LeafPairing

/-!
# The connection of the normalized frame in L³

For Corollary `st:coulomb-restart:smooth-family:overlap`. Let `P = O⁻¹ΓO + O⁻¹dO`, `O = exp φ`, be
the connection of the normalized frame on a leaf where `‖Γ‖_{H¹} ≤ γ₀(C_S,K)`. Since `|O| = √3` acts
by isometries and `|dO| ≤ |dφ|`, one has `|P| ≤ |Γ| + |dφ|`. The interpolation
`‖F‖₃ ≤ ‖F‖₂^{1/2}‖F‖₆^{1/2} ≤ C_S^{1/2}(‖F‖₂ + ‖∇F‖₂)` for `F = Γ, dφ` gives
`‖P‖₃ ≤ C_S^{1/2}(1 + 2C_R)γ₀`. Moreover `|O - 1| ≤ |φ|` belongs to `L⁶`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold NormedSpace
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Harmonic (X volumeMeasure)
open Restart (interpolate_three mem_of_smooth product_bound)

local notation "I" => 𝓘(ℝ, X)

/-- The exponential of a skew matrix satisfies `|exp z - 1| ≤ |z|`. -/
theorem exponential_sub_one (z : Skew₃) : ‖exp (z : Mat₃) - 1‖ ≤ ‖z‖ := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => exp (s • (z : Mat₃)))
      (fderiv ℝ exp (s • (z : Mat₃)) (z : Mat₃)) s := by
    have h₁ : HasDerivAt (fun s : ℝ => s • (z : Mat₃)) (z : Mat₃) s :=
      ((hasDerivAt_id' s).smul_const (z : Mat₃)).congr_deriv (one_smul ℝ _)
    exact ((Elliptic.Gauge.exp_smooth (A := Mat₃)).differentiable (by simp)
      (s • (z : Mat₃))).hasFDerivAt.comp_hasDerivAt s h₁
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (hd s).hasDerivWithinAt)
    fun s _ => InitialFrame.exponential_le (Skew₃.smul_mem s z.property) (z : Mat₃)
  rw [one_smul, zero_smul, exp_zero] at h
  exact h

section Interpolation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : BilinearField I X} (hg : IsRiemannian I g)

/-- A smooth one-form with `‖F‖₂ + ‖∇F‖₂ ≤ η ≤ 1` satisfies `‖F‖₃ ≤ C_S^{1/2} η`. -/
theorem field_three {C η : ℝ} (hs : IsSlice hg) (hS : IsSobolev hg C) {F : Field X V 1}
    (hF : Smooth F) (h₂ : Mem hg 2 F) (hd : Mem hg 2 (cov hg.toSmoothMetric F))
    (h : size hg 2 F + size hg 2 (cov hg.toSmoothMetric F) ≤ η) (h₁ : η ≤ 1) :
    Mem hg 3 F ∧ size hg 3 F ≤ C ^ (1 / 2 : ℝ) * η := by
  have h₆ := sobolev_field hS hs (Or.inl rfl) hF h₂.finite hd.finite
  have hf : ENNReal.ofReal C * eLpNorm (length hg (cov hg.toSmoothMetric F)) 2
      (volumeMeasure hg) < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.finite
  have h₃ := interpolate_three (hF.length_continuous hg) (volumeMeasure hg)
  have ht : eLpNorm (length hg F) 2 (volumeMeasure hg) ^ (1 / 2 : ℝ) *
      eLpNorm (length hg F) 6 (volumeMeasure hg) ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₂.finite.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h₆.trans_lt hf).ne)
  refine ⟨mem_of_smooth hF (h₃.trans_lt ht), ?_⟩
  have h₄ := ENNReal.toReal_mono hf.ne h₆
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS.1] at h₄
  have h₅ := ENNReal.toReal_mono ht.ne h₃
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h₅
  exact (product_bound ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hS.1 h₄ h₅
    h h₁).1

/-- A field whose length is bounded by the sum of two lengths. -/
theorem mem_of_length {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {i : ℕ}
    {F : Field X Mat₃ i} {G : Field X V i} {H : Field X W i} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hF : Smooth F) (hG : Mem hg p G) (hH : Mem hg p H)
    (h : ∀ x, length hg F x ≤ length hg G x + length hg H x) :
    Mem hg p F ∧ size hg p F ≤ size hg p G + size hg p H := by
  have hb : eLpNorm (length hg F) p (volumeMeasure hg) ≤
      eLpNorm (length hg G) p (volumeMeasure hg) + eLpNorm (length hg H) p (volumeMeasure hg) := by
    refine (eLpNorm_mono_real (g := length hg G + length hg H) fun x => ?_).trans
      (eLpNorm_add_le hG.memLp.1 hH.memLp.1 hp)
    rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
    exact h x
  have ht := ENNReal.add_lt_top.mpr ⟨hG.finite, hH.finite⟩
  refine ⟨mem_of_smooth hF (hb.trans_lt ht), ?_⟩
  rw [size, size, size, ← ENNReal.toReal_add hG.finite.ne hH.finite.ne]
  exact ENNReal.toReal_mono ht.ne hb

end Interpolation

section Window

variable {a b C_S K C_A t : ℝ} (D : WindowData a b C_S K C_A) (ht : t ∈ Icc a b)

/-- The external connection of the window on a leaf. -/
theorem connection_classes (h : D.connectionNorm ht ≤ windowThreshold C_S K) :
    Mem (D.riemannian ht) 2 (D.connection t) ∧ Mem (D.riemannian ht) 3 (D.connection t) ∧
      size (D.riemannian ht) 3 (D.connection t) ≤
        C_S ^ (1 / 2 : ℝ) * windowThreshold C_S K := by
  have hF := D.connection_smooth ht
  have hi := ((D.leaf ht).smooth_class (F := D.connection t) hF (D.connection_mem ht)
    ((D.connectionClass_ae ht).mono fun x hx j => (hx j).trans (components_axis _ _ _))).1
  exact ⟨hi.value, field_three (D.riemannian ht) (D.slice ht) (D.sobolev t ht) hF hi.value
    hi.derivative h (windowThreshold_le.trans gaugeThreshold_le_one)⟩

variable (h : D.connectionNorm ht ≤ windowThreshold C_S K)
include h

/-- The logarithm on a leaf, `‖dφ‖₂ + ‖∇dφ‖₂ ≤ 2C_Rγ₀`. -/
theorem logarithm_classes : MemLp (D.leafLogarithm t).representative 6
      (volumeMeasure (D.riemannian ht)) ∧
    Mem (D.riemannian ht) 2 (differential (D.leafLogarithm t).representative) ∧
      Mem (D.riemannian ht) 3 (differential (D.leafLogarithm t).representative) ∧
        size (D.riemannian ht) 3 (differential (D.leafLogarithm t).representative) ≤
          C_S ^ (1 / 2 : ℝ) * (2 * inverseConstant C_S K * windowThreshold C_S K) := by
  have hγ := h.trans windowThreshold_le
  have hr := (D.leafLogarithm_regular ht hγ).1
  have hl := (D.leafLogarithm_spec ht hγ).1
  have hG := (D.coulomb_gauge ht h windowThreshold_le).2.2.1 _ hl.1 hl.2
  obtain ⟨hX, hN⟩ := (D.leaf ht).smooth_potential hr
  have hs : size (D.riemannian ht) 2 (differential (D.leafLogarithm t).representative) +
      size (D.riemannian ht) 2 (cov (D.riemannian ht).toSmoothMetric
        (differential (D.leafLogarithm t).representative)) ≤
          2 * inverseConstant C_S K * windowThreshold C_S K := hN.trans_le hG.size_le.1
  have h₁ : 2 * inverseConstant C_S K * windowThreshold C_S K ≤ 1 := by
    have h₂ := window_radius (K := K) D.one_le_S
    have h₃ := gaugeRadius_le_one (C := C_S) (K := K)
    have h₄ := mul_pos (zero_lt_one.trans_le (inverseConstant_one_le (K := K) D.one_le_S))
      (windowThreshold_pos (K := K) D.one_le_S)
    linarith
  exact ⟨hX.value, hX.differential, field_three (D.riemannian ht) (D.slice ht) (D.sobolev t ht)
    (smooth_differential (D.riemannian ht).toSmoothMetric hr.contMDiff) hX.differential hX.hessian
      hs h₁⟩

/-- The rotation satisfies `O - 1 ∈ L⁶`. -/
theorem rotation_six : MemLp (fun x => D.leafRotation t x - 1) 6
    (volumeMeasure (D.riemannian ht)) := by
  refine (logarithm_classes D ht h).1.mono ((D.leafRotation_smooth ht
    (h.trans windowThreshold_le)).sub contDiff_const).continuous.aestronglyMeasurable
      (.of_forall fun x => ?_)
  exact exponential_sub_one _

/-- The pointwise bound `|P| ≤ |Γ| + |dφ|`. -/
theorem normalized_length (x : X) : length (D.riemannian ht) (D.normalizedConnection ht) x ≤
    length (D.riemannian ht) (D.connection t) x +
      length (D.riemannian ht) (differential (D.leafLogarithm t).representative) x := by
  have hγ := h.trans windowThreshold_le
  have ho := gaugeRotation_orthogonal (D.leafLogarithm t) x
  have hi : (D.leafRotation t x)⁻¹ = (D.leafRotation t x).transpose :=
    Matrix.inv_eq_left_inv ho
  have ho' : ((D.leafRotation t x)⁻¹).transpose * (D.leafRotation t x)⁻¹ = 1 := by
    rw [hi, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp ho
  let P₁ : Field X Mat₃ 1 :=
    leftProduct (fun y => (D.leafRotation t y)⁻¹) (rightProduct (D.connection t) (D.leafRotation t))
  let P₂ : Field X Mat₃ 1 :=
    leftProduct (fun y => (D.leafRotation t y)⁻¹) (differential (D.leafRotation t))
  have he : length (D.riemannian ht) (D.normalizedConnection ht) x =
      length (D.riemannian ht) (P₁ + P₂) x := by
    refine length_congr (D.riemannian ht) (MultilinearMap.ext fun v => ?_)
    refine (D.normalizedConnection_apply ht hγ x v).trans ?_
    have h₁ : mvfderiv I (D.leafRotation t) x (v 0) = fderiv ℝ (D.leafRotation t) x (v 0) := by
      rw [mvfderiv, mfderiv_eq_fderiv]
      rfl
    change _ = (D.leafRotation t x)⁻¹ * (D.connection t x v * D.leafRotation t x) +
      (D.leafRotation t x)⁻¹ * mvfderiv I (D.leafRotation t) x (v 0)
    rw [h₁, ← mul_assoc]
  rw [he]
  refine (length_add_le (D.riemannian ht) P₁ P₂ x).trans (add_le_add ?_ ?_)
  · exact (length_leftRotation (D.riemannian ht) (O := fun y => (D.leafRotation t y)⁻¹) ho' _).trans
      (length_rightRotation (D.riemannian ht) ho _)
  · refine (length_leftRotation (D.riemannian ht) (O := fun y => (D.leafRotation t y)⁻¹) ho'
      _).trans ?_
    rw [← one_mul (length (D.riemannian ht) (differential (D.leafLogarithm t).representative) x)]
    refine length_le_values (D.riemannian ht) zero_le_one fun v => ?_
    rw [one_mul, differential_apply, differential_apply, mvfderiv, mvfderiv, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv]
    exact (congrArg norm (InitialFrame.fderiv_rotation (D.leafLogarithm_regular ht hγ).1 x
      (v 0))).trans_le
        (InitialFrame.exponential_le ((D.leafLogarithm t).representative x).property _)

/-- The connection of the normalized frame is of class `L²` and
`‖P‖₃ ≤ C_S^{1/2}(1 + 2C_R)γ₀`. -/
theorem normalized_classes : Mem (D.riemannian ht) 2 (D.normalizedConnection ht) ∧
    Mem (D.riemannian ht) 3 (D.normalizedConnection ht) ∧
      size (D.riemannian ht) 3 (D.normalizedConnection ht) ≤ C_S ^ (1 / 2 : ℝ) *
        (windowThreshold C_S K + 2 * inverseConstant C_S K * windowThreshold C_S K) := by
  have hs : Smooth (D.normalizedConnection ht) := rotational_smooth (D.riemannian ht)
    (D.normalizedFrame_frame ht (h.trans windowThreshold_le))
  obtain ⟨g₂, g₃, g₄⟩ := connection_classes D ht h
  obtain ⟨-, f₂, f₃, f₄⟩ := logarithm_classes D ht h
  have h₂ := mem_of_length (D.riemannian ht) one_le_two hs g₂ f₂ (normalized_length D ht h)
  have h₃ := mem_of_length (D.riemannian ht) (by norm_num) hs g₃ f₃ (normalized_length D ht h)
  refine ⟨h₂.1, h₃.1, h₃.2.trans ?_⟩
  rw [mul_add]
  exact add_le_add g₄ f₄

end Window

end Curvature.Coulomb.Overlap
