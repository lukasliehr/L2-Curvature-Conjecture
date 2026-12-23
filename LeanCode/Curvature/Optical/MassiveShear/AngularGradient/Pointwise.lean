import Curvature.Optical.MassiveShear.AngularGradient.Envelope

/-!
# Pointwise bounds for the sources of the residual block

For `st:fd116-2:angular-gradient`. The sectional sizes are `q` for the optical coefficients, `z` for
the components of the split and `n` for its normal derivative. The first source of the angular
derivative is at most `|D_ωχ| + (3/2)Kn + 3Kqz`. The second one differs from `Ξ` and the contraction
of the incoming derivative by at most `5|D_ωχ||κ| + 13Kq² + 5Kqz + 2Kn`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open Massive (W₂ stf Covector)
open PhaseSlab (chiHat tau)
open Sharp (X)
open Sharp.Frame (Word)
open Transverse (Sized)

private theorem first_algebra {x c d r a K n n' k q z z' : ℝ} (hx : x ≤ d)
    (hc : c ≤ a*n' + 2*(1 : ℕ)*k*a*z') (hr : r ≤ 3/2) (h₀ : 0 ≤ r) (ha : a ≤ K) (h₁ : 0 ≤ a)
    (hn : n' ≤ n) (h₂ : 0 ≤ n') (hk : k ≤ q) (h₃ : 0 ≤ k) (hz : z' ≤ z) (h₄ : 0 ≤ z') :
    x + r*c ≤ d + (3/2*K)*n + (3*K)*(q*z) := by
  have hK := h₁.trans ha
  have hq := h₃.trans hk
  have e₁ : a*n' ≤ K*n := mul_le_mul ha hn h₂ hK
  have e₂ : k*z' ≤ q*z := mul_le_mul hk hz h₄ hq
  have e₃ : a*(k*z') ≤ K*(q*z) := mul_le_mul ha e₂ (mul_nonneg h₃ h₄) hK
  have e₄ : c ≤ K*n + 2*(K*(q*z)) := by
    refine hc.trans ?_
    push_cast
    linarith
  have e₅ : 0 ≤ K*n + 2*(K*(q*z)) :=
    add_nonneg (mul_nonneg hK (h₂.trans hn)) (mul_nonneg zero_le_two
      (mul_nonneg hK (mul_nonneg hq (h₄.trans hz))))
  have e₆ : r*c ≤ 3/2*(K*n + 2*(K*(q*z))) :=
    (mul_le_mul_of_nonneg_left e₄ h₀).trans (mul_le_mul_of_nonneg_right hr e₅)
  linarith

theorem Transverse.Sized.smul {p : ℝ≥0∞} {f : X → ℝ} {a : ℝ} (h : Sized p f a) {c : ℝ}
    (hc : 0 ≤ c) : Sized p (fun y => c * f y) (c*a) :=
  h.of_le hc (continuous_const.mul h.continuous) fun y => by rw [abs_mul,abs_of_nonneg hc]

/-- The normal field is jointly smooth. -/
theorem unit_joint {S : ℝ} (G : Geometry S) : G.phase.JointVector fun p θ => G.phase.N p θ :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_N hψ hθ⟩

/-! ### Continuity of the entries -/

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)

theorem rotatedPair_covector (y : X) (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ)
    (i : Fin 2) : (C.rotatedPair U V y).ofLp.2 i = (V ![C.E y i] : ℂ) := by
  change Complex.I * (C.pair U 0 y).ofLp.2 i + (C.pair 0 V y).ofLp.2 i = _
  rw [C.pair_covector,C.pair_covector]
  simp

theorem rotatedPair_tensor (y : X) {U : (ℝ × Space) [×2]→L[ℝ] ℝ} (V : (ℝ × Space) [×1]→L[ℝ] ℝ)
    (hs : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU : (G.phase.jet (C.Φ y) θ).stf U = U) (w : Word 2) :
    (C.rotatedPair U V y).ofLp.1.val w = Complex.I * (U fun i => C.E y (w i) : ℂ) := by
  have h₁ : (C.pair 0 V y).ofLp.1.val w = 0 := by
    rw [C.pair_zero_fst]
    rfl
  have h₂ := C.pair_tensor y (V := 0) hs hU (w 0) (w 1)
  have hw : w = ![w 0,w 1] := by funext a; fin_cases a <;> rfl
  have he : (fun i => C.E y (w i)) = ![C.E y (w 0),C.E y (w 1)] := by
    funext a; fin_cases a <;> rfl
  rw [← hw] at h₂
  change Complex.I * (C.pair U 0 y).ofLp.1.val w + (C.pair 0 V y).ofLp.1.val w = _
  rw [h₁,h₂,he,add_zero]

/-- The entries of a continuous family of pairs are continuous. -/
theorem rotatedPair_entries {U : X → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {V : X → (ℝ × Space) [×1]→L[ℝ] ℝ} (hc : Continuous fun y => C.rotatedPair (U y) (V y) y)
    (hs : ∀ y, AngularGeometry.pull (G.phase.proj (C.Φ y) θ) (U y) = U y)
    (hU : ∀ y, (G.phase.jet (C.Φ y) θ).stf (U y) = U y) :
    (∀ w : Word 2, Continuous fun y => U y fun i => C.E y (w i)) ∧
      ∀ i : Fin 2, Continuous fun y => V y ![C.E y i] := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℂ (stf ℂ) Covector).continuous.comp hc
  refine ⟨fun w => ?_,fun i => ?_⟩
  · have h₁ : Continuous fun y => (C.rotatedPair (U y) (V y) y).ofLp.1.val w :=
      (EuclideanSpace.proj (𝕜 := ℂ) w).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp h))
    refine (Complex.continuous_im.comp h₁).congr fun y => ?_
    rw [Function.comp_apply,C.rotatedPair_tensor y (V y) (hs y) (hU y) w]
    simp
  · have h₁ : Continuous fun y => (C.rotatedPair (U y) (V y) y).ofLp.2 i :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp (continuous_snd.comp h)
    refine (Complex.continuous_re.comp h₁).congr fun y => ?_
    rw [Function.comp_apply,C.rotatedPair_covector y (U y) (V y) i,Complex.ofReal_re]

end Sheet

/-! ### Sizes on a cut -/

theorem Geometry.optical_sizes {S : ℝ} (G : Geometry S) (θ : Sphere) (p : ℝ × Space) :
    (G.phase.size p θ (two (G.phase.jet p θ).theta) ≤ G.opticalSize θ p ∧
      G.phase.size p θ (two (G.phase.jet p θ).chi) ≤ G.opticalSize θ p ∧
        G.phase.size p θ (two (G.phase.jet p θ).eta) ≤ G.opticalSize θ p) ∧
      G.phase.size p θ (AngularGeometry.one (G.phase.jet p θ).kappa) ≤ G.opticalSize θ p ∧
        |(G.phase.jet p θ).d| ≤ G.opticalSize θ p := by
  have h₁ := G.phase.size_nonneg (p := p) (θ := θ) (two (G.phase.jet p θ).chi)
  have h₂ := G.phase.size_nonneg (p := p) (θ := θ) (two (G.phase.jet p θ).eta)
  have h₃ := G.phase.size_nonneg (p := p) (θ := θ) (AngularGeometry.one (G.phase.jet p θ).zeta)
  have h₄ := G.phase.size_nonneg (p := p) (θ := θ) (AngularGeometry.one (G.phase.jet p θ).kappa)
  have h₅ := abs_nonneg (G.phase.jet p θ).d
  have h₆ : G.phase.size p θ (two (G.phase.jet p θ).theta) ≤
      G.phase.size p θ (two (G.phase.jet p θ).chi) +
        G.phase.size p θ (two (G.phase.jet p θ).eta) := by
    rw [show (G.phase.jet p θ).theta = (G.phase.jet p θ).chi + (G.phase.jet p θ).eta from rfl,
      map_add]
    exact G.phase.size_add _ _
  rw [G.opticalSize_eq]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> linarith

/-- The trace-free part of the null form is at most `q`. -/
theorem Geometry.chiHat_size {S : ℝ} (G : Geometry S) (θ : Sphere) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : G.phase.size p θ (two (chiHat G.phase p θ)) ≤
      G.phase.size p θ (two (G.phase.jet p θ).chi) := by
  rw [chiHat_stf G.phase hp (mem_univ θ)]
  exact stf_size hp (mem_univ θ) ((chi_screen G.phase).screen p hp θ (mem_univ θ))

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)

section Split
include H

theorem Split.component_sizes (y : X) :
    D.phase.size ((D.sheet v θ t).Φ y) θ (D.at U t ((D.sheet v θ t).Φ y) θ) ≤
        ‖D.components v θ U Z (t.val,y)‖ ∧
      D.phase.size ((D.sheet v θ t).Φ y) θ (D.at Z t ((D.sheet v θ t).Φ y) θ) ≤
        ‖D.components v θ U Z (t.val,y)‖ := by
  have hs := (H.fields t).1.screen ((D.sheet v θ t).Φ y) (D.sheet v θ t).time θ (mem_univ θ)
  have h : ‖D.components v θ U Z (t.val,y)‖ ^ 2 =
      D.phase.size ((D.sheet v θ t).Φ y) θ (D.at U t ((D.sheet v θ t).Φ y) θ) ^ 2 +
        D.phase.size ((D.sheet v θ t).Φ y) θ (D.at Z t ((D.sheet v θ t).Φ y) θ) ^ 2 := by
    rw [H.components_eq v θ t y]
    exact (congrArg (· ^ 2) ((D.sheet v θ t).skewPair_norm y)).trans
      ((D.sheet v θ t).pair_norm_sq y hs (H.at_stf t ((D.sheet v θ t).κ y) θ))
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem Split.normal_sizes (y : X) :
    D.phase.size ((D.sheet v θ t).Φ y) θ (D.phase.DP θ (fun q => D.at U t q θ)
        ((D.sheet v θ t).Φ y) (D.phase.N ((D.sheet v θ t).Φ y) θ)) ≤ ‖normalU D U Z v θ t y‖ ∧
      D.phase.size ((D.sheet v θ t).Φ y) θ (D.phase.DP θ (fun q => D.at Z t q θ)
        ((D.sheet v θ t).Φ y) (D.phase.N ((D.sheet v θ t).Φ y) θ)) ≤
          ‖normalU D U Z v θ t y‖ := by
  have h := H.normalU_size v θ t y
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem Split.normalU_continuous : Continuous (normalU D U Z v θ t) := by
  have h₁ : D.phase.ScreenTensor θ fun p =>
      D.phase.DP θ (fun q => D.at U t q θ) p (D.phase.N p θ) :=
    screen_tensor (ScreenField.DP (H.fields t).1 (unit_joint D.toGeometry)) (mem_univ θ)
  have h₂ : D.phase.ScreenTensor θ fun p =>
      D.phase.DP θ (fun q => D.at Z t q θ) p (D.phase.N p θ) :=
    screen_tensor (ScreenField.DP (H.fields t).2 (unit_joint D.toGeometry)) (mem_univ θ)
  rw [normalU,Sheet.skew_eq]
  exact ((D.sheet v θ t).tensors_smooth h₁ (ScreenTensor.zero (mem_univ θ))).continuous.sub
    (((D.sheet v θ t).tensors_smooth (ScreenTensor.zero (mem_univ θ)) h₂).continuous.const_smul
      Complex.I)

/-- The normal derivative of the split is of size `η` in `L²` on every cut. -/
theorem Split.normal_sized :
    Sized 2 (fun y => ‖normalU D U Z v θ t y‖) (2*(transverseCost T prof * η)) := by
  have hc := D.transverseCost_nonneg
  refine ⟨(H.normalU_continuous v θ t).norm,
    mul_nonneg zero_le_two (mul_nonneg hc D.size.1),?_⟩
  rw [eLpNorm_norm]
  refine (density_norm (.of_forall fun y => ((D.plane v θ t).J_range y).1) one_le_two
    ENNReal.ofNat_ne_top _).trans ((mul_le_mul' le_rfl (H.normalU_norm v θ t)).trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]

/-- The components of the split are of size `η` in `L⁴` on every cut. -/
theorem Split.components_four :
    Sized 4 (fun y => ‖D.components v θ U Z (t.val,y)‖) (splitCost T prof * η) :=
  ((H.components_order v θ t).1.sized (mul_nonneg (splitCost_nonneg T prof) D.size.1)).2.1

end Split

variable {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1)

section Velocity
include hϑ
variable (D)

theorem speed_root (y : X) : √(D.slab.metric ((D.sheet v θ t).Φ y)
    (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ))
      (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ))) ≤ K := by
  have hz : (t.val,y) ∈ ClosedData.cylinder 0 S X := ClosedData.mem (p := (t.val,y)) t.property
  have h₁ := (D.face v θ).speed_le (D.bounds v θ) hϑ hz
  rwa [D.speed_eq ϑ (p := (D.face v θ).Φ (t.val,y)) t.property] at h₁

/-- The contraction of a tensor with the angular velocity. -/
theorem flip_le (B : (ℝ × Space) [×2]→L[ℝ] ℝ) (i : Fin 2) (y : X) :
    |(untwo B).flip (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ))
      ((D.sheet v θ t).E y i)| ≤ 2*K * D.phase.size ((D.sheet v θ t).Φ y) θ B := by
  have hw (b : Fin 2) : (fun k => (D.sheet v θ t).E y (![i,b] k)) =
      ![(D.sheet v θ t).E y i,(D.sheet v θ t).E y b] := by
    funext k
    fin_cases k <;> rfl
  have h (b : Fin 2) : |(D.sheet v θ t).velocity (direction θ ϑ) b y *
      B ![(D.sheet v θ t).E y i,(D.sheet v θ t).E y b]| ≤
        K * D.phase.size ((D.sheet v θ t).Φ y) θ B := by
    rw [abs_mul,← hw b]
    exact mul_le_mul (D.velocity_le v θ t hϑ b y) ((D.sheet v θ t).component_le y B ![i,b])
      (abs_nonneg _) D.K_pos.le
  rw [(D.sheet v θ t).flip_expand,Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))

end Velocity

/-! ### The first source -/

include H hϑ in
/-- `|D_ωχ̂ + √2[D_ω,d_P]Z|_stf| ≤ |D_ωχ| + (3/2)K|D_NZ| + 3Kq|Z|`. -/
theorem Split.first_le (y : X) : D.phase.size ((D.sheet v θ t).Φ y) θ
    (D.residualFirst Z t ((D.sheet v θ t).Φ y) θ (direction θ ϑ)) ≤
      D.mag θ (fun p => two (D.phase.dchi p θ (direction θ ϑ))) ((D.sheet v θ t).Φ y) +
        (3/2*K) * ‖normalU D U Z v θ t y‖ + (3*K) * (D.opticalSize θ ((D.sheet v θ t).Φ y) *
          ‖D.components v θ U Z (t.val,y)‖) := by
  have hp : ((D.sheet v θ t).Φ y).1 ∈ Icc 0 S := (D.sheet v θ t).time
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have e₁ := dang_chiHat (P := D.phase) (p := (D.sheet v θ t).Φ y) hp hθ (direction θ ϑ)
  have h₁ := stf_size (P := D.phase) (p := (D.sheet v θ t).Φ y) hp hθ
    ((D.dchi_tensor ϑ).screen _ hp)
  rw [← e₁] at h₁
  have h₂ := stf_size (P := D.phase) (p := (D.sheet v θ t).Φ y) hp hθ
    (angularCommutator_screen hp hθ (direction θ ϑ) (D.at Z t))
  have h₃ := angularCommutator_le (P := D.phase) (p := (D.sheet v θ t).Φ y) hp hθ
    (direction θ ϑ) (H.fields t).2
  have h₄ := D.speed_root v θ t hϑ y
  have h₅ := (H.normal_sizes v θ t y).2
  have h₆ := (H.component_sizes v θ t y).2
  have h₇ := (D.optical_sizes θ ((D.sheet v θ t).Φ y)).1.1
  rw [Prepared.residualFirst]
  refine (D.phase.size_add _ _).trans ?_
  rw [D.phase.size_smul,abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact first_algebra h₁ (h₂.trans h₃) Real.sqrt_two_lt_three_halves.le (Real.sqrt_nonneg 2) h₄
    (Real.sqrt_nonneg _) h₅ (D.phase.size_nonneg _) h₇ (D.phase.size_nonneg _) h₆
    (D.phase.size_nonneg _)

end Prepared

end Curvature.Optical.MassiveShear
