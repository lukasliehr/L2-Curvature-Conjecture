import Curvature.Optical.MassiveShear.Symbols.Order

/-!
# Derivatives of arrays and their bounds in moving coordinates

For `st:fd116-1:coefficients`. A spatial derivative raises the order by one and an angular
derivative preserves it. Let `Φ_τ(·,θ)` be a family of charts with inverse `y`, whose inverse
differential `C` has order `0` and whose angular derivative at fixed `x` has order `-1`. Then the
differential of `H(y(z,θ),θ)` is the pullback of `D_xH∘C∘(dz-∂_θΦ dθ)+∂_θH dθ`, again of the same
order, so every mixed derivative of the pullback has the same decay.
-/

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open JetProducts (jet)
open Sharp (X)

variable {ι : Type*} {F G Z : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Window} {s s' : ℝ}

/-- The spatial differential of an array. -/
def dx (u : ι → Space × X → F) (τ : ι) (q : Space × X) : Space →L[ℝ] F :=
  (fderiv ℝ (u τ) q).comp (.inl ℝ Space X)

/-- The angular differential of an array at a fixed position. -/
def dθ (u : ι → Space × X → F) (τ : ι) (q : Space × X) : X →L[ℝ] F :=
  (fderiv ℝ (u τ) q).comp (.inr ℝ Space X)

/-- The differential of the dilated array. -/
theorem zoom_fderiv {u : ι → Space × X → F} {τ : ι} {x : Space} {q : Space × X}
    (hu : DifferentiableAt ℝ (u τ) (zoom x q)) :
    fderiv ℝ (u τ ∘ zoom x) q = (fderiv ℝ (u τ) (zoom x q)).comp (zoomL x) :=
  (hu.hasFDerivAt.comp q (zoom_deriv x q)).fderiv

namespace Order

variable {u : ι → Space × X → F}

/-- Near a fixed angle the dilated arrays are differentiable. -/
private theorem near (h : Order Ω s u) (τ : ι) (x : Space) {θ : X} (hθ : θ ∈ Ω.K) :
    ∀ᶠ q : Space × X in 𝓝 (0,θ), DifferentiableAt ℝ (u τ) (zoom x q) := by
  have hn : ∀ᶠ q : Space × X in 𝓝 (0,θ), q.2 ∈ Ω.W :=
    continuous_snd.continuousAt.eventually_mem (Ω.isOpen.mem_nhds (Ω.subset hθ))
  exact hn.mono fun q hq => (h.smooth τ _ q.2 hq).differentiableAt (by simp)

private theorem partial_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Order Ω s u) (T : E →L[ℝ] Space × X) (hT : ‖T‖ ≤ 1) {c : Space → ℝ} (hc : ∀ x, 0 < c x)
    (he : ∀ x, (zoomL x).comp T = c x • T) (m : ℕ) : ∃ C : ℝ, ∀ τ x, ∀ θ ∈ Ω.K,
      jet m ((fun q => (fderiv ℝ (u τ) q).comp T) ∘ zoom x) (0,θ) ≤
        (c x)⁻¹ * (C * weight x ^ (-s)) := by
  obtain ⟨C,-,hC⟩ := h.const (m+1)
  refine ⟨C,fun τ x θ hθ => ?_⟩
  let L : ((Space × X) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (c x)⁻¹ • (ContinuousLinearMap.compL ℝ E (Space × X) F).flip T
  have hL : ‖L‖ ≤ (c x)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr (hc x)).le fun A => ?_
    change ‖(c x)⁻¹ • A.comp T‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hc x)).le]
    exact mul_le_mul_of_nonneg_left ((A.opNorm_comp_le T).trans
      (mul_le_of_le_one_right (norm_nonneg A) hT)) (inv_pos.mpr (hc x)).le
  have h₁ : (fun q => (fderiv ℝ (u τ) q).comp T) ∘ zoom x =ᶠ[𝓝 (0,θ)]
      fun q => L (fderiv ℝ (u τ ∘ zoom x) q) := by
    filter_upwards [h.near τ x hθ] with q hq
    change (fderiv ℝ (u τ) (zoom x q)).comp T =
      (c x)⁻¹ • (fderiv ℝ (u τ ∘ zoom x) q).comp T
    rw [zoom_fderiv hq,ContinuousLinearMap.comp_assoc,he,ContinuousLinearMap.comp_smul,
      inv_smul_smul₀ (hc x).ne']
  have h₂ := zoomed h.smooth τ x (Ω.subset hθ)
  rw [JetProducts.congr h₁ m]
  refine (jet_post L (h₂.fderiv_right (by simp)) m).trans ?_
  exact mul_le_mul hL (JetProducts.derivative.trans (hC τ x θ hθ)) JetProducts.nonneg
    (inv_pos.mpr (hc x)).le

/-- A spatial derivative raises the order by one. -/
theorem dx (h : Order Ω s u) : Order Ω (s+1) (dx u) := by
  refine ⟨fun τ x θ hθ => ((h.smooth τ x θ hθ).fderiv_right (by simp)).clm_comp contDiffAt_const,
    fun m => ?_⟩
  obtain ⟨C,hC⟩ := h.partial_bound (.inl ℝ Space X) (ContinuousLinearMap.norm_inl_le_one ..)
    (c := weight) weight_pos (fun x => by ext v <;> simp [zoomL]) m
  refine ⟨C,fun τ x θ hθ => (hC τ x θ hθ).trans_eq ?_⟩
  rw [neg_add,Real.rpow_add (weight_pos x),Real.rpow_neg_one]
  ring

/-- An angular derivative at a fixed position preserves the order. -/
theorem dθ (h : Order Ω s u) : Order Ω s (dθ u) := by
  refine ⟨fun τ x θ hθ => ((h.smooth τ x θ hθ).fderiv_right (by simp)).clm_comp contDiffAt_const,
    fun m => ?_⟩
  obtain ⟨C,hC⟩ := h.partial_bound (.inr ℝ Space X) (ContinuousLinearMap.norm_inr_le_one ..)
    (c := fun _ => 1) (fun _ => one_pos) (fun x => by ext v <;> simp [zoomL]) m
  exact ⟨C,fun τ x θ hθ => (hC τ x θ hθ).trans_eq (by rw [inv_one,one_mul])⟩

/-- Compositions of operator arrays. -/
theorem clm_comp {a : ι → Space × X → F →L[ℝ] G} {b : ι → Space × X → Z →L[ℝ] F}
    (ha : Order Ω s a) (hb : Order Ω s' b) : Order Ω (s+s') fun τ q => (a τ q).comp (b τ q) :=
  ha.bilinear (ContinuousLinearMap.compL ℝ Z F G) hb

/-- Values of operator arrays. -/
theorem clm_apply {a : ι → Space × X → F →L[ℝ] G} {b : ι → Space × X → F}
    (ha : Order Ω s a) (hb : Order Ω s' b) : Order Ω (s+s') fun τ q => a τ q (b τ q) :=
  ha.bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hb

end Order

/-- A family of charts with its inverse `y` and the inverse `C` of the spatial differential. -/
structure Inverse (Ω : Window) (Φ : ι → Space × X → Z) (y : ι → Z × X → Space)
    (C : ι → Space × X → Z →L[ℝ] Space) : Prop where
  smooth : ∀ τ x, ∀ θ ∈ Ω.W, ContDiffAt ℝ ∞ (Φ τ) (x,θ)
  regular : ∀ τ z, ∀ θ ∈ Ω.W, ContDiffAt ℝ ∞ (y τ) (z,θ)
  right : ∀ τ z, ∀ θ ∈ Ω.W, Φ τ (y τ (z,θ),θ) = z
  inv : ∀ τ x, ∀ θ ∈ Ω.W, ∀ w, C τ (x,θ) (dx Φ τ (x,θ) w) = w
  order_C : Order Ω 0 C
  order_θ : Order Ω (-1) (dθ Φ)

/-- The differential of a pulled back array, before the pullback. -/
def lift (Φ : ι → Space × X → Z) (C : ι → Space × X → Z →L[ℝ] Space) (u : ι → Space × X → F)
    (τ : ι) (q : Space × X) : (Z × X) →L[ℝ] F :=
  (dx u τ q).comp ((C τ q).comp (.fst ℝ Z X - (dθ Φ τ q).comp (.snd ℝ Z X))) +
    (dθ u τ q).comp (.snd ℝ Z X)

namespace Inverse

variable {Φ : ι → Space × X → Z} {y : ι → Z × X → Space} {C : ι → Space × X → Z →L[ℝ] Space}
    (h : Inverse Ω Φ y C) {u : ι → Space × X → F}
include h

/-- The lifted differential has the order of the array. -/
theorem lift (hu : Order Ω s u) : Order Ω s (lift Φ C u) := by
  have h₁ : Order Ω (-1) fun τ q => ContinuousLinearMap.fst ℝ Z X -
      (MassiveShear.dθ Φ τ q).comp (.snd ℝ Z X) := by
    refine ((Order.constant _).mono (by norm_num)).sub ?_
    simpa only [add_zero] using h.order_θ.clm_comp (Order.constant (.snd ℝ Z X))
  have h₂ := hu.dx.clm_comp (h.order_C.clm_comp h₁)
  have h₃ := hu.dθ.clm_comp (Order.constant (.snd ℝ Z X))
  rw [add_zero] at h₃
  exact Order.add (by convert h₂ using 1; ring) h₃

omit [NormedSpace ℝ Z] h in
private theorem near {θ : X} (hθ : θ ∈ Ω.W) (z : Z) : ∀ᶠ q : Z × X in 𝓝 (z,θ), q.2 ∈ Ω.W :=
  continuous_snd.continuousAt.eventually_mem (Ω.isOpen.mem_nhds hθ)

/-- The differential of the inverse chart. -/
theorem inverse_deriv (τ : ι) (z : Z) {θ : X} (hθ : θ ∈ Ω.W) (w : Z × X) :
    fderiv ℝ (y τ) (z,θ) w = C τ (y τ (z,θ),θ) (w.1 - dθ Φ τ (y τ (z,θ),θ) w.2) := by
  have hy := ((h.regular τ z θ hθ).differentiableAt (by simp)).hasFDerivAt
  have hΦ := ((h.smooth τ (y τ (z,θ)) θ hθ).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (fun q : Z × X => Φ τ (y τ q,q.2))
      ((fderiv ℝ (Φ τ) (y τ (z,θ),θ)).comp ((fderiv ℝ (y τ) (z,θ)).prod (.snd ℝ Z X))) (z,θ) :=
    HasFDerivAt.comp (g := Φ τ) (f := fun q : Z × X => (y τ q,q.2)) (z,θ) hΦ
      (hy.prodMk hasFDerivAt_snd)
  have h₂ : HasFDerivAt (fun q : Z × X => Φ τ (y τ q,q.2)) (.fst ℝ Z X) (z,θ) :=
    hasFDerivAt_fst.congr_of_eventuallyEq ((near hθ z).mono fun q hq => h.right τ q.1 q.2 hq)
  have h₃ : fderiv ℝ (Φ τ) (y τ (z,θ),θ) (fderiv ℝ (y τ) (z,θ) w,w.2) = w.1 :=
    congrArg (fun L => L w) (h₁.unique h₂)
  have h₄ : dx Φ τ (y τ (z,θ),θ) (fderiv ℝ (y τ) (z,θ) w) =
      w.1 - dθ Φ τ (y τ (z,θ),θ) w.2 := by
    rw [← h₃,eq_sub_iff_add_eq]
    change fderiv ℝ (Φ τ) (y τ (z,θ),θ) (fderiv ℝ (y τ) (z,θ) w,0) +
      fderiv ℝ (Φ τ) (y τ (z,θ),θ) (0,w.2) = _
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [← h₄,h.inv τ _ θ hθ]

/-- The differential of a pulled back array. -/
theorem pull_deriv (τ : ι) (z : Z) {θ : X} (hθ : θ ∈ Ω.W)
    (hu : DifferentiableAt ℝ (u τ) (y τ (z,θ),θ)) :
    HasFDerivAt (fun q : Z × X => u τ (y τ q,q.2)) (MassiveShear.lift Φ C u τ (y τ (z,θ),θ))
      (z,θ) := by
  have hy := ((h.regular τ z θ hθ).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (fun q : Z × X => u τ (y τ q,q.2))
      ((fderiv ℝ (u τ) (y τ (z,θ),θ)).comp ((fderiv ℝ (y τ) (z,θ)).prod (.snd ℝ Z X))) (z,θ) :=
    HasFDerivAt.comp (g := u τ) (f := fun q : Z × X => (y τ q,q.2)) (z,θ) hu.hasFDerivAt
      (hy.prodMk hasFDerivAt_snd)
  convert h₁ using 1
  refine ContinuousLinearMap.ext fun w => ?_
  change fderiv ℝ (u τ) (y τ (z,θ),θ) (C τ (y τ (z,θ),θ) (w.1 - dθ Φ τ (y τ (z,θ),θ) w.2),0) +
    fderiv ℝ (u τ) (y τ (z,θ),θ) (0,w.2) = fderiv ℝ (u τ) (y τ (z,θ),θ) (fderiv ℝ (y τ) (z,θ) w,w.2)
  rw [h.inverse_deriv τ z hθ w,← map_add,Prod.mk_add_mk,add_zero,zero_add]

/-- The derivative of a pulled back array in the labels, at a fixed angle. -/
theorem pull_fst (τ : ι) (z : Z) {θ : X} (hθ : θ ∈ Ω.W)
    (hu : DifferentiableAt ℝ (u τ) (y τ (z,θ),θ)) :
    HasFDerivAt (fun z => u τ (y τ (z,θ),θ))
      ((dx u τ (y τ (z,θ),θ)).comp (C τ (y τ (z,θ),θ))) z := by
  have h₁ : HasFDerivAt (fun z => u τ (y τ (z,θ),θ))
      ((MassiveShear.lift Φ C u τ (y τ (z,θ),θ)).comp (.inl ℝ Z X)) z :=
    HasFDerivAt.comp (g := fun q : Z × X => u τ (y τ q,q.2)) (f := fun z => (z,θ)) z
      (h.pull_deriv τ z hθ hu) (hasFDerivAt_prodMk_left z θ)
  convert h₁ using 1
  refine ContinuousLinearMap.ext fun w => ?_
  change _ = dx u τ (y τ (z,θ),θ) (C τ (y τ (z,θ),θ) (w - dθ Φ τ (y τ (z,θ),θ) 0)) +
    dθ u τ (y τ (z,θ),θ) 0
  rw [map_zero,map_zero,sub_zero,add_zero]
  rfl

/-- Every mixed derivative in the moving coordinates decays with the order of the array. -/
theorem pull (hu : Order Ω s u) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ τ z, ∀ θ ∈ Ω.K,
    ‖iteratedFDeriv ℝ m (fun q : Z × X => u τ (y τ q,q.2)) (z,θ)‖ ≤
      A * weight (y τ (z,θ)) ^ (-s) := by
  induction m generalizing F with
  | zero =>
    obtain ⟨A,h₀,hA⟩ := hu.value
    exact ⟨A,h₀,fun τ z θ hθ => by rw [norm_iteratedFDeriv_zero]; exact hA τ _ θ hθ⟩
  | succ m ih =>
    obtain ⟨A,h₀,hA⟩ := ih (h.lift hu)
    refine ⟨A,h₀,fun τ z θ hθ => ?_⟩
    have he : fderiv ℝ (fun q : Z × X => u τ (y τ q,q.2)) =ᶠ[𝓝 (z,θ)]
        fun q => MassiveShear.lift Φ C u τ (y τ q,q.2) :=
      (near (Ω.subset hθ) z).mono fun q hq => (h.pull_deriv τ q.1 hq
        ((hu.smooth τ _ q.2 hq).differentiableAt (by simp))).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hA τ z θ hθ

end Inverse
end Curvature.Optical.MassiveShear
