import Curvature.Dispersive.TwoPoint.Path
import Curvature.Initial.RoundCaps

/-!
# Pairings with an aligned isometry

The derivative of an angular derivative of the phase in a direction tangent to the slice is close
to the Euclidean product given by alignment. The difference of two normals is close to the image
of the chord between the two directions.
-/

open Set Module Manifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

open Angular (Sphere Space planeAt)
open Coarea (vectorLength)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}

/-- The ambient velocity of the line on the sphere. -/
theorem line_velocity (θ : Sphere) (v : planeAt θ) :
    HasDerivAt (fun s => (line θ v s).val) v.val 0 := by
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Sphere → Space) := contMDiff_coe_sphere
  have h := line_deriv (hs.mdifferentiable (by simp) θ) v
  have hv : angularD (fun ν : Sphere => ν.val) θ v = v.val := by
    obtain ⟨w,rfl⟩ := (Angular.identifyPlane θ).surjective v
    exact angularD_apply (F := Space) (fun ν : Sphere => ν.val) θ w
  rwa [hv] at h

namespace PhaseFamily

variable (h : PhaseFamily (V := V) I g J t P j o u) {p : M} {X Y : TangentSpace I p}

include h in
theorem tangent_nonneg (hX : mvfderiv I t p X = 0) : 0 ≤ g p X X := by
  rw [← h.length_sq hX]
  exact sq_nonneg _

include h in
/-- The Cauchy inequality for vectors tangent to the slice. -/
theorem pair_le (hX : mvfderiv I t p X = 0) (hY : mvfderiv I t p Y = 0) :
    |g p X Y| ≤ vectorLength g X * vectorLength g Y := by
  have hs : g p Y X = g p X Y := h.metric.symm p Y X
  have ha := h.tangent_nonneg hX
  have hb := h.tangent_nonneg hY
  have hc : (g p X Y) ^ 2 ≤ g p X X * g p Y Y := by
    rcases eq_or_ne Y 0 with rfl | hn
    · simp
    have hp := h.spatial_positive hY hn
    have h₁ : mvfderiv I t p (g p Y Y • X - g p X Y • Y) = 0 := by
      rw [map_sub,map_smul,map_smul,hX,hY,smul_zero,smul_zero,sub_zero]
    have h₂ := h.tangent_nonneg h₁
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hs] at h₂
    have h₃ : 0 ≤ g p Y Y * (g p X X * g p Y Y - g p X Y ^ 2) := by linarith
    linarith [(mul_nonneg_iff_of_pos_left hp).mp h₃]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (vectorLength_nonneg _) (vectorLength_nonneg _))
  rwa [mul_pow,h.length_sq hX,h.length_sq hY]

include h in
/-- The triangle inequality for vectors tangent to the slice. -/
theorem length_add (hX : mvfderiv I t p X = 0) (hY : mvfderiv I t p Y = 0) :
    vectorLength g (X + Y) ≤ vectorLength g X + vectorLength g Y := by
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg (vectorLength_nonneg _) (vectorLength_nonneg _)) |>.2
  have h₁ : mvfderiv I t p (X + Y) = 0 := by rw [map_add,hX,hY,add_zero]
  have h₂ := (abs_le.mp (h.pair_le hX hY)).2
  have h₃ : g p Y X = g p X Y := h.metric.symm p Y X
  rw [h.length_sq h₁,add_sq,h.length_sq hX,h.length_sq hY]
  simp only [map_add,add_apply,h₃]
  linarith

section Isometry

variable {Q : Space →L[ℝ] TangentSpace I p} (hQ₀ : ∀ x, mvfderiv I t p (Q x) = 0)
    (hQ : ∀ x y, g p (Q x) (Q y) = ⟪x,y⟫)

include hQ in
omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem isometry_length (x : Space) : vectorLength g (Q x) = ‖x‖ := by
  rw [vectorLength,hQ,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg x)]

include hQ₀ hQ

/-- The pairing estimate for a direction at which the normal is aligned. -/
theorem label_pair {ε δ : ℝ} (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50) {θ : Sphere}
    (hN : vectorLength g (h.N p θ - Q θ.val) +
      angularLength g (h.dN p θ - Q.comp (planeAt θ).subtypeL) ≤ δ) (h₂ : h.D2At ε p θ)
    {v : planeAt θ} (hv : ‖v‖ = 1) (hX : mvfderiv I t p X = 0) (z : Space) :
    |mvfderiv I (h.label θ v) p X - ⟪v.val,z⟫| ≤
      vectorLength g X / 40 + vectorLength g (X - Q z) := by
  have hb := h.b_pos p θ
  have h₂' : |h.b p θ - 1| + ‖h.db p θ‖ ≤ ε := h₂
  have hb₁ : |h.b p θ - 1| ≤ ε := (le_add_of_nonneg_right (norm_nonneg (h.db p θ))).trans h₂'
  have hb₂ : ‖h.db p θ‖ ≤ ε := (le_add_of_nonneg_left (abs_nonneg _)).trans h₂'
  have hlow : 799/800 ≤ h.b p θ := by linarith [(abs_le.mp hb₁).1]
  have hi : (h.b p θ)⁻¹ ≤ 800/799 := by
    rw [inv_le_comm₀ hb (by norm_num)]
    exact (by norm_num : (800/799:ℝ)⁻¹ = 799/800).trans_le hlow
  have hi₀ : 0 < (h.b p θ)⁻¹ := inv_pos.mpr hb
  have h₃ : |(h.b p θ)⁻¹ - 1| ≤ 800/799 * (1/800) := by
    have : (h.b p θ)⁻¹ - 1 = (h.b p θ)⁻¹ * (1 - h.b p θ) := by
      rw [mul_sub,mul_one,inv_mul_cancel₀ hb.ne']
    rw [this,abs_mul,abs_of_pos hi₀,abs_sub_comm]
    exact mul_le_mul hi (hb₁.trans hε) (abs_nonneg _) (by norm_num)
  have h₄ : |h.db p θ v| ≤ 1/800 :=
    ((h.db p θ).le_opNorm v).trans (by rw [hv,mul_one]; exact hb₂.trans hε)
  have h₅ : vectorLength g (h.dN p θ v - Q v.val) ≤ 1/50 := by
    have := le_angularLength (g := g) (h.dN p θ - Q.comp (planeAt θ).subtypeL) v
    rw [hv,mul_one] at this
    exact this.trans (((le_add_of_nonneg_left (vectorLength_nonneg _)).trans hN).trans hδ)
  have hQv : vectorLength g (Q v.val) = 1 := (isometry_length hQ v.val).trans hv
  have hN₁ : vectorLength g (h.N p θ) = 1 := by rw [vectorLength,h.N_unit,Real.sqrt_one]
  let D := Coarea.sliceGradient I g t (h.label θ v) p
  have hD₀ : mvfderiv I t p D = 0 := sliceGradient_tangent h.toTemporalSlab _ p
  have hD : D - Q v.val = (h.b p θ)⁻¹ • (h.dN p θ v - Q v.val) +
      (((h.b p θ)⁻¹ - 1) • Q v.val + (-((h.b p θ)⁻¹^2 * h.db p θ v)) • h.N p θ) := by
    change Coarea.sliceGradient I g t (h.label θ v) p - _ = _
    rw [h.grad_label]
    module
  have t₁ : mvfderiv I t p (h.dN p θ v - Q v.val) = 0 := by
    rw [map_sub,h.dN_tangent,hQ₀,sub_zero]
  have t₂ (c : ℝ) {Z : TangentSpace I p} (hZ : mvfderiv I t p Z = 0) :
      mvfderiv I t p (c • Z) = 0 := by rw [map_smul,hZ,smul_zero]
  have hl : vectorLength g (D - Q v.val) ≤ 1/40 := by
    rw [hD]
    refine (h.length_add (t₂ _ t₁) (by rw [map_add,t₂ _ (hQ₀ _),t₂ _ (h.N_tangent p θ),
      add_zero])).trans ?_
    refine (add_le_add_right (h.length_add (t₂ _ (hQ₀ _)) (t₂ _ (h.N_tangent p θ))) _).trans ?_
    rw [vectorLength_smul,vectorLength_smul,vectorLength_smul,hQv,hN₁,mul_one,mul_one,abs_neg,
      abs_mul,abs_of_pos hi₀,abs_of_nonneg (sq_nonneg (h.b p θ)⁻¹)]
    have h₆ : (h.b p θ)⁻¹ * vectorLength g (h.dN p θ v - Q v.val) ≤ 800/799 * (1/50) :=
      mul_le_mul hi h₅ (vectorLength_nonneg _) (by norm_num)
    have h₇ : (h.b p θ)⁻¹ ^ 2 * |h.db p θ v| ≤ (800/799) ^ 2 * (1/800) :=
      mul_le_mul (pow_le_pow_left₀ hi₀.le hi 2) h₄ (abs_nonneg _) (by norm_num)
    norm_num at h₃ h₆ h₇ ⊢
    linarith
  have hd : mvfderiv I (h.label θ v) p X - ⟪v.val,z⟫ =
      g p (D - Q v.val) X + g p (Q v.val) (X - Q z) := by
    rw [← hQ v.val z,← sliceGradient_pair h.toTemporalSlab (h.label θ v) hX]
    simp only [map_sub,sub_apply]
    ring
  have t₃ : mvfderiv I t p (D - Q v.val) = 0 := by rw [map_sub,hD₀,hQ₀,sub_zero]
  have t₄ : mvfderiv I t p (X - Q z) = 0 := by rw [map_sub,hX,hQ₀,sub_zero]
  rw [hd]
  refine (abs_add_le _ _).trans (add_le_add ((h.pair_le t₃ hX).trans ?_)
    ((h.pair_le (hQ₀ _) t₄).trans_eq (by rw [hQv,one_mul])))
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_left hl (vectorLength_nonneg _)

omit hQ in
/-- The difference of the errors of the normals at two directions. -/
theorem normal_difference {δ : ℝ} (hN : ∀ θ : Sphere, vectorLength g (h.N p θ - Q θ.val) +
      angularLength g (h.dN p θ - Q.comp (planeAt θ).subtypeL) ≤ δ) (θ ν : Sphere) :
    vectorLength g ((h.N p ν - Q ν.val) - (h.N p θ - Q θ.val)) ≤
      δ * (Real.pi/2 * ‖ν.val - θ.val‖) := by
  have hδ : 0 ≤ δ := (add_nonneg (vectorLength_nonneg _) (angularLength_nonneg _)).trans (hN θ)
  have ht (α : Sphere) : mvfderiv I t p (h.N p α - Q α.val) = 0 := by
    rw [map_sub,h.N_tangent,hQ₀,sub_zero]
  set W := (h.N p ν - Q ν.val) - (h.N p θ - Q θ.val) with hW
  have hW₀ : mvfderiv I t p W = 0 := by rw [hW,map_sub,ht,ht,sub_zero]
  let B : E →L[ℝ] ℝ := g p W
  let Q' : Space →L[ℝ] E := Q
  let f : Sphere → ℝ := fun α => g p W (h.N p α - Q α.val)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 f := by
    have h₁ : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 fun α : Sphere =>
        (show E from h.N p α) - Q' α.val :=
      ((h.N_angle p).of_le (by simp)).sub
        (Q'.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2) (m := 1)))
    exact B.contDiff.contMDiff.comp h₁
  have hd (α : Sphere) (v : planeAt α) :
      angularD f α v = g p W (h.dN p α v - Q v.val) := by
    refine angularD_of_line (hf.mdifferentiable one_ne_zero α) ?_
    exact B.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((h.N_line p v).sub (Q'.hasFDerivAt.comp_hasDerivAt (0:ℝ) (line_velocity α v)))
  have hb (α : Sphere) : ‖Initial.RoundCaps.differential f α‖ ≤ vectorLength g W * δ := by
    rw [angularD_eq hf]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (vectorLength_nonneg _) hδ) fun v => ?_
    rw [hd,Real.norm_eq_abs,mul_assoc]
    refine (h.pair_le hW₀ (by rw [map_sub,h.dN_tangent,hQ₀,sub_zero])).trans
      (mul_le_mul_of_nonneg_left ?_ (vectorLength_nonneg _))
    refine (le_angularLength (g := g) (h.dN p α - Q.comp (planeAt α).subtypeL) v).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (vectorLength_nonneg _)).trans (hN α)) (norm_nonneg v)
  have h₁ := Initial.RoundCaps.increment hf hb θ ν
  have h₂ : f ν - f θ = vectorLength g W ^ 2 := by
    rw [h.length_sq hW₀]
    exact (map_sub (g p W) _ _).symm
  rw [h₂,Real.norm_of_nonneg (sq_nonneg _)] at h₁
  have h₃ := Initial.RoundCaps.dist_le θ ν
  rw [Subtype.dist_eq,dist_eq_norm] at h₃
  rcases (vectorLength_nonneg W : 0 ≤ vectorLength g W).eq_or_lt with h₄ | h₄
  · rw [← h₄]
    positivity
  · have h₅ : vectorLength g W ≤ δ * Angular.roundAngle θ ν := by
      refine le_of_mul_le_mul_left ?_ h₄
      calc _ = vectorLength g W ^ 2 := (sq _).symm
        _ ≤ _ := h₁
        _ = _ := by ring
    exact h₅.trans (mul_le_mul_of_nonneg_left h₃ hδ)

/-- The derivative in the direction of the difference of two normals. -/
theorem label_normals {ε δ : ℝ} (hε : ε ≤ 1/800) (hδ : δ ≤ 1/50)
    (hN : ∀ θ : Sphere, vectorLength g (h.N p θ - Q θ.val) +
      angularLength g (h.dN p θ - Q.comp (planeAt θ).subtypeL) ≤ δ) {θ ν : Sphere}
    (h₂ : h.D2At ε p θ)
    (h₄ : vectorLength g (h.N p ν - h.N p θ) ≤ (1 + ε) * ‖ν.val - θ.val‖)
    {v : planeAt θ} (hv : ‖v‖ = 1) :
    |mvfderiv I (h.label θ v) p (h.L p ν) - ⟪v.val,ν.val⟫| ≤ ‖ν.val - θ.val‖ / 12 := by
  have hX : mvfderiv I t p (h.N p ν - h.N p θ) = 0 := by
    rw [map_sub,h.N_tangent,h.N_tangent,sub_zero]
  have h₅ := h.label_pair hQ₀ hQ hε hδ (hN θ) h₂ hv hX (ν.val - θ.val)
  have h₆ : mvfderiv I (h.label θ v) p (h.N p ν - h.N p θ) =
      mvfderiv I (h.label θ v) p (h.L p ν) := by
    have h₇ : h.L p ν = (h.N p ν - h.N p θ) + h.L p θ := by
      rw [L,L]
      abel
    rw [h₇,map_add,h.L_label,add_zero]
  have h₇ : ⟪v.val,ν.val - θ.val⟫ = ⟪v.val,ν.val⟫ := by
    rw [inner_sub_right,sub_eq_self,real_inner_comm]
    have hv' : v.val ∈ (ℝ ∙ θ.val)ᗮ := Angular.planeAt_eq θ ▸ v.property
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv'
  rw [h₆,h₇] at h₅
  have h₈ : h.N p ν - h.N p θ - Q (ν.val - θ.val) =
      (h.N p ν - Q ν.val) - (h.N p θ - Q θ.val) := by
    rw [map_sub]
    abel
  rw [h₈] at h₅
  have h₉ := h.normal_difference hQ₀ hN θ ν
  have hδ₀ : 0 ≤ δ := (add_nonneg (vectorLength_nonneg _) (angularLength_nonneg _)).trans (hN θ)
  have hd : 0 ≤ ‖ν.val - θ.val‖ := norm_nonneg _
  have h₁₀ : δ * (Real.pi/2 * ‖ν.val - θ.val‖) ≤ 1/50 * (2 * ‖ν.val - θ.val‖) :=
    mul_le_mul hδ (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hd)
      (by positivity) (by norm_num)
  have h₁₁ : (1 + ε) * ‖ν.val - θ.val‖ ≤ 801/800 * ‖ν.val - θ.val‖ :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  linarith

end Isometry

end PhaseFamily

end Curvature.Dispersive
