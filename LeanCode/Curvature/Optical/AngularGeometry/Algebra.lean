import Curvature.Optical.AngularGeometry.Joint
import Curvature.Optical.AngularGeometry.Contract

/-!
# Angular derivatives of the frame and of the coefficients on the slab

`st:first-angular:algebra`, parts (a) to (f), at every point of the slab, its included endpoints
and every angle. The identities are those of the chart calculus in the preferred charts.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A} {r s : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ϑ : TangentSpace 𝓘(ℝ,G) θ)

/-! ### The frame -/

section Frame

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
variable (D) in
/-- `d_ω T = 0`. -/
theorem angular_T (p : ℝ × M) : angular G (fun _ : A => D.T p) θ ϑ = 0 := by
  rw [angular,mfderiv_const]
  rfl

include hp hθ

/-- `d_ω L = W`. -/
theorem angular_L : angular G (P.L p) θ ϑ = P.W p θ ϑ := by
  rw [(Fibre.of_vector (Y := P.L) (fun _ h => comp_L _ h) hp hθ).angular ϑ hp hθ,W_at ϑ hp hθ]
  exact LocalOptics.dot_L (Θ := G) ϑ (mem_point hp hθ)

/-- `d_ω B = -W`. -/
theorem angular_B : angular G (P.B p) θ ϑ = -P.W p θ ϑ := by
  rw [(Fibre.of_vector (Y := P.B) (fun _ h => comp_B _ h) hp hθ).angular ϑ hp hθ,W_at ϑ hp hθ]
  exact LocalOptics.dot_B (Θ := G) ϑ (mem_point hp hθ)

/-- `W` belongs to the screen. -/
theorem W_screen : P.proj p θ (P.W p θ ϑ) = P.W p θ ϑ := by
  rw [W_at ϑ hp hθ,proj_at hp hθ]
  exact LocalOptics.proj_W (Θ := G) ϑ (mem_point hp hθ)

/-- `(d_ω Π)X = -g(X,W)N - g(X,N)W`. -/
theorem angular_proj (X : ℝ × E) : angular G (P.proj p) θ ϑ X =
    -D.metric p X (P.W p θ ϑ) • P.N p θ - D.metric p X (P.N p θ) • P.W p θ ϑ := by
  rw [(Fibre.proj hp).angular ϑ hp hθ,W_at ϑ hp hθ,metric_at (P := P) hp hθ,N_at hp hθ]
  exact LocalOptics.dot_proj (Θ := G) ϑ (mem_point hp hθ) X

end Frame

/-! ### The coefficients -/

section Coefficients

include hp hθ

/-- `d_ω d = (κ+U)(W)`. -/
theorem angular_d : angular G (fun θ => (P.jet p θ).d) θ ϑ =
    (P.jet p θ).kappa (P.W p θ ϑ) + (P.jet p θ).U (P.W p θ ϑ) := by
  rw [(Fibre.of_jet hp LocalOptics.smooth_d).angular ϑ hp hθ,W_at ϑ hp hθ,jet_at hp hθ]
  exact LocalOptics.dot_d (Θ := G) ϑ (mem_point hp hθ)

/-- `d_ω d = (2κ-v)(W)`. -/
theorem angular_d' : angular G (fun θ => (P.jet p θ).d) θ ϑ =
    2 * (P.jet p θ).kappa (P.W p θ ϑ) - (P.jet p θ).v (P.W p θ ϑ) := by
  rw [angular_d hp hθ,Jet.U,sub_apply]
  ring

/-- `d_ω ν = (2κ+v)(W)`. -/
theorem angular_nu : angular G (fun θ => (P.jet p θ).nu) θ ϑ =
    2 * (P.jet p θ).kappa (P.W p θ ϑ) + (P.jet p θ).v (P.W p θ ϑ) := by
  rw [(Fibre.of_jet hp LocalOptics.smooth_nu).angular ϑ hp hθ,W_at ϑ hp hθ,jet_at hp hθ]
  exact LocalOptics.dot_nu (Θ := G) ϑ (mem_point hp hθ)

/-- `𝔡κ = η(W,·) - δW♭`. -/
theorem dang_kappa : P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ =
    (P.jet p θ).eta (P.W p θ ϑ) - (P.jet p θ).delta • D.metric p (P.W p θ ϑ) := by
  have h : P.Fibre p θ (fun θ => (P.jet p θ).kappa) _ :=
    Fibre.of_jet hp LocalOptics.smooth_kappa
  rw [h.dang₁ ϑ hp hθ,W_at ϑ hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.dang_kappa (Θ := G) ϑ (mem_point hp hθ)

/-- `𝔡v = -q_n W♭`. -/
theorem dang_v : P.dang₁ p (fun θ => (P.jet p θ).v) θ ϑ =
    -((P.jet p θ).qn • D.metric p (P.W p θ ϑ)) := by
  have h : P.Fibre p θ (fun θ => (P.jet p θ).v) _ := Fibre.of_jet hp LocalOptics.smooth_v
  rw [h.dang₁ ϑ hp hθ,W_at ϑ hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.dang_v (Θ := G) ϑ (mem_point hp hθ)

/-- `𝔡U = η(W,·) - dW♭`. -/
theorem dang_U : P.dang₁ p (fun θ => (P.jet p θ).U) θ ϑ =
    (P.jet p θ).eta (P.W p θ ϑ) - (P.jet p θ).d • D.metric p (P.W p θ ϑ) := by
  have h : P.Fibre p θ (fun θ => (P.jet p θ).U) _ := Fibre.of_jet hp LocalOptics.smooth_U
  rw [h.dang₁ ϑ hp hθ,W_at ϑ hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.dang_U (Θ := G) ϑ (mem_point hp hθ)

end Coefficients

/-! ### Section differentials and musical isomorphisms -/

section Music

variable {f : ℝ × M → A → ℝ} {a : ℝ × M → A → (ℝ × E) →L[ℝ] ℝ} {S C : ℝ × M → A → Form (ℝ × E)}

theorem gradP_at {f : ℝ × M → ℝ} {f' : Components E M G ℝ}
    (h : P.Scalar (chart_mem_maximalAtlas θ) θ f f') (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.gradP θ f p = (P.optical p θ).gradP (f' (preferred_atlas p)) (P.point p θ) :=
  ContinuousLinearMap.ext fun X => by
    rw [PositivePhase.gradP,ContinuousLinearMap.comp_apply,h.diff_at hp hθ,proj_at hp hθ]
    rfl

theorem gradP_fibre {f' : Components E M G ℝ} (h : ∀ θ' ∈ (chartAt G θ).source ∩ O,
    P.Scalar (chart_mem_maximalAtlas θ) θ' (fun p => f p θ') f') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) : P.Fibre p θ (fun θ' => P.gradP θ' (fun p' => f p' θ') p)
      ((P.optical p θ).gradP (f' (preferred_atlas p))) where
  smooth := (Patch.Smooth.D ((h θ (preferred_angle hθ)).smooth _ (preferred_atlas p))).comp
    LocalOptics.smooth_proj
  value θ' hθ' := ContinuousLinearMap.ext fun X => by
    have hd := (h θ' hθ').diff_value hθ' (preferred_atlas p) hp (preferred_source p)
      (P.proj p θ' X)
    rw [frame_preferred,(Fibre.proj hp).value θ' hθ'] at hd
    rw [PositivePhase.gradP,ContinuousLinearMap.comp_apply,(Fibre.proj hp).value θ' hθ',hd]
    rfl

include hp hθ

/-- `𝔡(∇̸f) = ∇̸(d_ω f) - (Nf)W♭`. -/
theorem dang_gradP (hf : P.JointFunction f) :
    P.dang₁ p (fun θ' => P.gradP θ' (fun p' => f p' θ') p) θ ϑ =
      P.gradP θ (fun p' => angular G (f p') θ ϑ) p -
        NormalSlab.diff J (fun p' => f p' θ) p (P.N p θ) • D.metric p (P.W p θ ϑ) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hf' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hf.comp hψ hθ'
  have ha := Scalar.angular (f := f) hf' (preferred_angle hθ) ϑ
  rw [(gradP_fibre hf' hp hθ).dang₁ ϑ hp hθ,gradP_at ha hp hθ,W_at ϑ hp hθ,
    metric_at (P := P) hp hθ,(hf' θ (preferred_angle hθ)).diff_at hp hθ,N_at hp hθ,
    turn_preferred]
  exact LocalOptics.dang_gradP (Θ := G) ϑ (hf _ (preferred_atlas p) _ hψ) (mem_point hp hθ)

omit [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ in
theorem ScreenField.covector (h : P.ScreenField (fun p θ => one (a p θ)))
    {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    {θ : A} (hθ : θ ∈ ψ.source ∩ O) : P.Tensor hψ θ (fun p => one (a p θ))
      (fun χ _ q => one (unone (tensorIn χ ψ (fun p θ => one (a p θ)) q))) := by
  simpa only [one_unone] using h.smooth.comp hψ hθ

omit [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ in
theorem ScreenField.form (h : P.ScreenField (fun p θ => two (S p θ)))
    {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    {θ : A} (hθ : θ ∈ ψ.source ∩ O) : P.Tensor hψ θ (fun p => two (S p θ))
      (fun χ _ q => two (untwo (tensorIn χ ψ (fun p θ => two (S p θ)) q))) := by
  simpa only [two_untwo] using h.smooth.comp hψ hθ

theorem ScreenField.fibre₁ (h : P.ScreenField (fun p θ => one (a p θ))) : P.Fibre p θ (a p)
    (fun q => unone (tensorIn (preferred p) (chartAt G θ) (fun p θ => one (a p θ)) q)) where
  smooth := (h.smooth.fibre hp hθ).smooth.clm unone
  value θ' hθ' := by
    have := (h.smooth.fibre hp hθ).value θ' hθ'
    rw [← this,unone_one]

theorem ScreenField.fibre₂ (h : P.ScreenField (fun p θ => two (S p θ))) : P.Fibre p θ (S p)
    (fun q => untwo (tensorIn (preferred p) (chartAt G θ) (fun p θ => two (S p θ)) q)) where
  smooth := (h.smooth.fibre hp hθ).smooth.clm untwo
  value θ' hθ' := by
    have := (h.smooth.fibre hp hθ).value θ' hθ'
    rw [← this,untwo_two]

omit hp hθ in
theorem ScreenField.screen₁ (h : P.ScreenField (fun p θ => one (a p θ))) :
    (P.optical p θ).Screen (fun q => one (unone (tensorIn (preferred p) (chartAt G θ)
      (fun p θ => one (a p θ)) q))) := by
  simp only [one_unone]
  exact h.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)

omit hp hθ in
theorem ScreenField.screen₂ (h : P.ScreenField (fun p θ => two (S p θ))) :
    (P.optical p θ).Screen (fun q => two (untwo (tensorIn (preferred p) (chartAt G θ)
      (fun p θ => two (S p θ)) q))) := by
  simp only [two_untwo]
  exact h.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)

/-- `d_ω(F♯) = (𝔡F)♯ - F(W)N`. -/
theorem angular_sharp (ha : P.ScreenField (fun p θ => one (a p θ))) :
    angular G (fun θ => D.sharp p (a p θ)) θ ϑ =
      D.sharp p (P.dang₁ p (a p) θ ϑ) - a p θ (P.W p θ ϑ) • P.N p θ := by
  have hf := ha.fibre₁ hp hθ
  have hs : P.Fibre p θ (fun θ => D.sharp p (a p θ)) (fun q => (P.optical p θ).sharp q
      (unone (tensorIn (preferred p) (chartAt G θ) (fun p θ => one (a p θ)) q))) := by
    refine ⟨LocalOptics.smooth_sharp hf.smooth,fun θ' hθ' => ?_⟩
    rw [NormalSlab.sharp,metric_at (P := P) hp hθ,hf.value θ' hθ']
    rfl
  rw [hs.angular ϑ hp hθ,sharp_at (P := P) hp hθ,hf.dang₁ ϑ hp hθ,W_at ϑ hp hθ,N_at hp hθ,
    hf.value θ (preferred_angle hθ)]
  exact LocalOptics.dot_sharp (Θ := G) ϑ ha.screen₁ (mem_point hp hθ)

/-- `d_ω F = 𝔡F - N♭ ⊗ F(W,·) - F(W,·) ⊗ N♭` for a symmetric screen tensor `F`. -/
theorem angular_symmetric (hS : P.ScreenField (fun p θ => two (S p θ)))
    (hs : ∀ X Y, S p θ X Y = S p θ Y X) (X Y : ℝ × E) : angular G (S p) θ ϑ X Y =
      P.dang₂ p (S p) θ ϑ X Y - D.metric p (P.N p θ) X * S p θ (P.W p θ ϑ) Y -
        S p θ (P.W p θ ϑ) X * D.metric p (P.N p θ) Y := by
  have hf := hS.fibre₂ hp hθ
  have hv := hf.value θ (preferred_angle hθ)
  rw [hf.angular ϑ hp hθ,hf.dang₂ ϑ hp hθ,W_at ϑ hp hθ,N_at hp hθ,metric_at (P := P) hp hθ]
  rw [hv] at hs ⊢
  exact LocalOptics.dot_symmetric (Θ := G) ϑ hS.screen₂ (mem_point hp hθ) hs X Y

end Music

/-! ### Products and contractions -/

section Products

variable {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} {H : ℝ × M → A → (ℝ × E) [×s]→L[ℝ] ℝ}
    {S C : ℝ × M → A → Form (ℝ × E)} {a : ℝ × M → A → (ℝ × E) →L[ℝ] ℝ}
include hp hθ

/-- `𝔡(F ⊗ G) = 𝔡F ⊗ G + F ⊗ 𝔡G` for all ranks. -/
theorem dang_tprod (hF : P.ScreenField F) (hH : P.ScreenField H) :
    P.dang p (fun θ => tprod (F p θ) (H p θ)) θ ϑ =
      tprod (P.dang p (F p) θ ϑ) (H p θ) + tprod (F p θ) (P.dang p (H p) θ ϑ) := by
  have h₁ := hF.smooth.fibre hp hθ
  have h₂ := hH.smooth.fibre hp hθ
  have h : P.Fibre p θ (fun θ => tprod (F p θ) (H p θ)) (fun q => tprod
      (tensorIn (preferred p) (chartAt G θ) F q) (tensorIn (preferred p) (chartAt G θ) H q)) :=
    ⟨((hF.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)).tprod
      (hH.chart (preferred_atlas p) (chart_mem_maximalAtlas θ))).smooth,
        fun θ' hθ' => by rw [h₁.value θ' hθ',h₂.value θ' hθ']⟩
  rw [h.dang ϑ hp hθ,h₁.dang ϑ hp hθ,h₂.dang ϑ hp hθ,h₁.value θ (preferred_angle hθ),
    h₂.value θ (preferred_angle hθ)]
  exact LocalOptics.dang_tprod (Θ := G) ϑ (hF.chart (preferred_atlas p) (chart_mem_maximalAtlas θ))
    (hH.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)) (mem_point hp hθ)

/-- `𝔡` commutes with the contraction of any two slots. -/
theorem dang_contract {F : ℝ × M → A → (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hF : P.ScreenField F)
    (i : Fin (r+2)) (j : Fin (r+1)) : P.dang p (fun θ => D.contract p i j (F p θ)) θ ϑ =
      D.contract p i j (P.dang p (F p) θ ϑ) := by
  have h₁ := hF.smooth.fibre hp hθ
  have hs := hF.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)
  have h : P.Fibre p θ (fun θ => D.contract p i j (F p θ))
      ((P.optical p θ).contract i j (tensorIn (preferred p) (chartAt G θ) F)) := by
    refine ⟨(LocalOptics.screen_contract i j hs).smooth,fun θ' hθ' => ?_⟩
    rw [h₁.value θ' hθ',contract_at (P := P) hp hθ]
    rfl
  rw [h.dang ϑ hp hθ,h₁.dang ϑ hp hθ,contract_at (P := P) hp hθ]
  exact LocalOptics.dang_contract (Θ := G) ϑ i j hs (mem_point hp hθ)

/-- The product rule for products of screen forms. -/
theorem dang_mul (hS : P.ScreenField (fun p θ => two (S p θ)))
    (hC : P.ScreenField (fun p θ => two (C p θ))) :
    P.dang₂ p (fun θ => D.mul p (S p θ) (C p θ)) θ ϑ =
      D.mul p (P.dang₂ p (S p) θ ϑ) (C p θ) + D.mul p (S p θ) (P.dang₂ p (C p) θ ϑ) := by
  have h₁ := hS.fibre₂ hp hθ
  have h₂ := hC.fibre₂ hp hθ
  have h : P.Fibre p θ (fun θ => D.mul p (S p θ) (C p θ)) (fun q => (P.optical p θ).mul q
      (untwo (tensorIn (preferred p) (chartAt G θ) (fun p θ => two (S p θ)) q))
      (untwo (tensorIn (preferred p) (chartAt G θ) (fun p θ => two (C p θ)) q))) := by
    refine ⟨(LocalOptics.screen_mul hS.screen₂ hC.screen₂).smooth_two,fun θ' hθ' => ?_⟩
    rw [h₁.value θ' hθ',h₂.value θ' hθ',NormalSlab.mul,metric_at (P := P) hp hθ]
    rfl
  rw [h.dang₂ ϑ hp hθ,h₁.dang₂ ϑ hp hθ,h₂.dang₂ ϑ hp hθ,h₁.value θ (preferred_angle hθ),
    h₂.value θ (preferred_angle hθ),mul_at (P := P) hp hθ,mul_at (P := P) hp hθ]
  exact LocalOptics.dang_mul (Θ := G) ϑ hS.screen₂ hC.screen₂ (mem_point hp hθ)

/-- The contraction with `γ⁻¹` in an orthonormal frame of the screen. -/
theorem contract_frame {ι : Type*} [Fintype ι] {e : ι → ℝ × E}
    (he : ∀ X, P.proj p θ X = ∑ B, D.metric p X (e B) • e B)
    {T : (ℝ × E) [×(r+2)]→L[ℝ] ℝ} (hT : pull (P.proj p θ) T = T) (i : Fin (r+2)) (j : Fin (r+1))
    (m : Fin r → ℝ × E) : D.contract p i j T m =
      ∑ B, T (i.insertNth (e B) (j.insertNth (e B) m) : Fin (r+2) → ℝ × E) := by
  have hL := P.laws hp hθ
  have hi (X Y : ℝ × E) : T (i.insertNth (P.proj p θ X) (j.insertNth Y m) :
      Fin (r+2) → ℝ × E) = T (i.insertNth X (j.insertNth Y m) : Fin (r+2) → ℝ × E) := by
    rw [← hT]
    refine congrArg T (funext fun k => ?_)
    refine Fin.succAboveCases i ?_ (fun k => ?_) k
    · rw [Fin.insertNth_apply_same,Fin.insertNth_apply_same]
      exact hL.proj_proj X
    · rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
  rw [NormalSlab.contract,contr_apply,trace_eq (g := D.metric p) hL.invertible hL.symm he
    fun X Y => by rw [pairForm_apply,pairForm_apply,hi]]
  rfl

/-- The product of two screen forms in an orthonormal frame of the screen. -/
theorem mul_frame {ι : Type*} [Fintype ι] {e : ι → ℝ × E}
    (he : ∀ X, P.proj p θ X = ∑ B, D.metric p X (e B) • e B) {S C : Form (ℝ × E)}
    (hS : ∀ X Y, S X (P.proj p θ Y) = S X Y) (X Y : ℝ × E) :
    D.mul p S C X Y = ∑ B, S X (e B) * C (e B) Y := by
  rw [mul_at (P := P) hp hθ]
  refine LocalOptics.mul_frame (mem_point hp hθ) (fun X => ?_) (fun X Y => ?_) X Y
  · rw [← proj_at hp hθ,← metric_at (P := P) hp hθ,he]
  · rw [← proj_at hp hθ,hS]

/-- The action of a screen form on a screen covector in an orthonormal frame of the screen. -/
theorem mulV_frame {ι : Type*} [Fintype ι] {e : ι → ℝ × E}
    (he : ∀ X, P.proj p θ X = ∑ B, D.metric p X (e B) • e B) {S : Form (ℝ × E)}
    {a : (ℝ × E) →L[ℝ] ℝ} (ha : ∀ Y, a (P.proj p θ Y) = a Y) (X : ℝ × E) :
    D.mulV p S a X = ∑ B, S X (e B) * a (e B) := by
  rw [mulV_at (P := P) hp hθ]
  refine LocalOptics.mulV_frame (mem_point hp hθ) (fun X => ?_) (fun Y => ?_) X
  · rw [← proj_at hp hθ,← metric_at (P := P) hp hθ,he]
  · rw [← proj_at hp hθ,ha]

/-- `𝔡(χ²) = Cχ + χC`. -/
theorem dang_chi_sq : P.dang₂ p (fun θ => D.mul p (P.jet p θ).chi (P.jet p θ).chi) θ ϑ =
    D.mul p (P.dchi p θ ϑ) (P.jet p θ).chi + D.mul p (P.jet p θ).chi (P.dchi p θ ϑ) := by
  have h : P.Fibre p θ (fun θ => D.mul p (P.jet p θ).chi (P.jet p θ).chi)
      (fun q => (P.optical p θ).mul q ((P.optical p θ).jet q).chi
        ((P.optical p θ).jet q).chi) := by
    have h₁ : P.Fibre p θ (fun θ => (P.jet p θ).chi) _ := Fibre.of_jet hp LocalOptics.smooth_chi
    refine ⟨(LocalOptics.screen_mul LocalOptics.screen_chi LocalOptics.screen_chi).smooth_two,
      fun θ' hθ' => ?_⟩
    rw [h₁.value θ' hθ',NormalSlab.mul,metric_at (P := P) hp hθ]
    rfl
  rw [h.dang₂ ϑ hp hθ,dchi_at ϑ hp hθ,mul_at (P := P) hp hθ,mul_at (P := P) hp hθ,jet_at hp hθ]
  exact LocalOptics.dang_mul (Θ := G) ϑ LocalOptics.screen_chi LocalOptics.screen_chi
    (mem_point hp hθ)

end Products

end Curvature.Optical.AngularGeometry.PositivePhase
