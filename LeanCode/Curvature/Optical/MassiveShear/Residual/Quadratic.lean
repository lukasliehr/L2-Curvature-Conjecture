import Curvature.Optical.MassiveShear.Differentiation.ScreenRules
import Curvature.Optical.MassiveShear.Residual.Twist
import Curvature.Optical.PhaseSlab.Expansion

/-!
# The angular derivative of the quadratic term

For `st:fd116-2:angular-equations`. A maximal slab has `k(N,N) = -tr_γ k_P`. So the product rule
for `𝒬 = ½τκ - χ̂·κ` with `D_ωκ = k_P(A,·) - δA♭` gives
`|D_ω𝒬| ≤ 5(|D_ωχ||κ| + |χ||k_P||A|)`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open ClosedData (coords)
open _root_.Curvature.Chart (Form)
open PhaseSlab (chiHat tau)

/-- The trace of the endomorphism `g⁻¹A` is the trace of the form `A` for `g`. -/
theorem traceL_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : Form V} (hg : g.IsInvertible) (hs : ∀ X Y, g X Y = g Y X)
    (A : Form V) :
    _root_.Curvature.Chart.traceL (g.inverse.comp A) = AngularGeometry.trace g A := by
  rw [_root_.Curvature.Chart.traceL_eq_sum _ (finBasis ℝ V),AngularGeometry.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := hs (g.inverse (A (finBasis ℝ V a)))
    (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap)
  have h₁ : g (g.inverse (A (finBasis ℝ V a))) = A (finBasis ℝ V a) := hg.self_apply_inverse _
  have h₂ := hg.self_apply_inverse ((finBasis ℝ V).coord a).toContinuousLinearMap
  rw [h₁,h₂] at h
  exact h.symm

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem trace_contract (D : NormalSlab J E M) (p : ℝ × M) (S : Form (ℝ × E)) :
    D.contract p 0 0 (two S) ![] = AngularGeometry.trace (D.metric p) S := by
  have h₀ : pairForm (two S) 0 0 ![] = S :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => rfl
  rw [NormalSlab.contract,contr_apply,h₀]

/-! ### Smooth screen fields -/

section Fields

variable (P) in
theorem kappa_screen : P.ScreenField fun p θ => one (P.jet p θ).kappa where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => comp_kappa hψ hθ⟩
  screen _ hp _ hθ := ContinuousMultilinearMap.ext fun m => (P.laws hp hθ).kappa_proj (m 0)

variable (P) in
theorem beta_screen : P.ScreenField fun p θ => one (P.beta p θ) where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => comp_beta hψ hθ⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    have h : P.proj p θ (P.proj p θ (m 0)) = P.proj p θ (m 0) := (P.laws hp hθ).proj_proj _
    change P.beta p θ (P.proj p θ (m 0)) = P.beta p θ (m 0)
    rw [PositivePhase.beta_apply,PositivePhase.beta_apply,h]

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem smul_screen {f : ℝ × M → A → ℝ} (hf : P.JointFunction f)
    {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.ScreenField fun p θ => f p θ • F p θ where
  smooth := .of fun ψ hψ => ⟨fun χ _ q => functionIn χ ψ f q • tensorIn χ ψ F q,fun _ hθ =>
    ⟨fun χ hχ => (hf χ hχ ψ hψ).smul (hF.smooth χ hχ ψ hψ),fun χ hχ p hp hx =>
      congrArg₂ (· • ·) ((hf.comp hψ hθ).value χ hχ p hp hx)
        ((hF.smooth.comp hψ hθ).value χ hχ p hp hx)⟩⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m =>
    congrArg (f p θ * ·) (DFunLike.congr_fun (hF.screen p hp θ hθ) m)

variable {S : ℝ × M → A → Form (ℝ × E)} {a : ℝ × M → A → (ℝ × E) →L[ℝ] ℝ}
    (hS : P.ScreenField fun p θ => two (S p θ)) (ha : P.ScreenField fun p θ => one (a p θ))
include hS ha

/-- The contraction `S·a` of a screen form and a screen covector is a screen field. -/
theorem mulV_screen : P.ScreenField fun p θ => one (D.mulV p (S p θ) (a p θ)) where
  smooth := .of fun ψ hψ => ⟨fun χ hχ q => one ((P.optics hχ hψ).mulV q
      (untwo (tensorIn χ ψ (fun p θ => two (S p θ)) q))
      (unone (tensorIn χ ψ (fun p θ => one (a p θ)) q))),fun θ hθ => by
    refine ⟨fun χ hχ => ?_,fun χ hχ p hp hx => ?_⟩
    · have h₁ := hS.chart hχ hψ
      have h₂ := ha.chart hχ hψ
      exact (LocalOptics.screen_mulV (P := P.optics hχ hψ)
        (A := fun q => untwo (tensorIn χ ψ (fun p θ => two (S p θ)) q))
        (a := fun q => unone (tensorIn χ ψ (fun p θ => one (a p θ)) q))
        (by simpa only [two_untwo] using h₁) (by simpa only [one_unone] using h₂)).smooth
    · have hq := P.mem_chart hp hx hθ
      have hR := P.jet_chart hχ hψ hp hx hθ
      have h₁ := (hS.form hψ hθ).value χ hχ p hp hx
      have h₂ := (ha.covector hψ hθ).value χ hχ p hp hx
      have h₃ := hR.sharp (P.laws hp hθ.2) (LocalOptics.laws hq)
        (fun X => ⟨_,frame_inverse hχ hx X⟩) (a := a p θ)
        (a' := unone (tensorIn χ ψ (fun p θ => one (a p θ)) (coords χ p,ψ θ)))
        fun X => DFunLike.congr_fun h₂ ![X]
      ext m
      have h₄ := DFunLike.congr_fun h₁ ![m 0,D.sharp p (a p θ)]
      refine h₄.trans ?_
      exact congrArg (untwo (tensorIn χ ψ (fun p θ => two (S p θ)) (coords χ p,ψ θ))
        (frame χ p (m 0))) h₃⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    have h (X Y : ℝ × E) : S p θ (P.proj p θ X) Y = S p θ X Y :=
      (form_proj hp hθ (hS.screen p hp θ hθ)).1 X Y
    exact h (m 0) (D.sharp p (a p θ))

end Fields

variable (P) in
theorem quad_screen : P.ScreenField fun p θ => one (quad P p θ) := by
  have h₁ := smul_screen (P := P) (PhaseSlab.joint_tau P)
    (ScreenField.const_smul (kappa_screen P) 2⁻¹)
  have h₂ := mulV_screen (chiHat_screen P) (kappa_screen P)
  refine (congrArg P.ScreenField ?_).mpr (ScreenField.sub h₁ h₂)
  funext p θ
  rw [quad,map_sub,map_smul]
  module

/-! ### The product rules for the angular derivative -/

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ϑ : TangentSpace 𝓘(ℝ,G) θ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
include hθ in
/-- The angular derivative depends on the values near the angle. -/
theorem dang_congr {F F' : A → (ℝ × E) [×r]→L[ℝ] ℝ} (h : ∀ θ' ∈ O, F θ' = F' θ') :
    P.dang p F θ ϑ = P.dang p F' θ ϑ := by
  have he : (fun θ' => AngularGeometry.pull (P.proj p θ') (F θ')) =ᶠ[𝓝 θ]
      fun θ' => AngularGeometry.pull (P.proj p θ') (F' θ') :=
    eventually_of_mem (P.isOpen.mem_nhds hθ) fun θ' hθ' => congrArg _ (h θ' hθ')
  exact congrArg (fun L : G →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ =>
    AngularGeometry.pull (P.proj p θ) (L ϑ)) he.mfderiv_eq

include hp hθ

theorem dang_smul_screen {f : ℝ × M → A → ℝ} (hf : P.JointFunction f)
    {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.dang p (fun θ => f p θ • F p θ) θ ϑ =
      angular G (f p) θ ϑ • F p θ + f p θ • P.dang p (F p) θ ϑ := by
  have h₁ := hf.fibre hp hθ
  have h₂ := hF.smooth.fibre hp hθ
  have hs := hF.chart (preferred_atlas p) (chart_mem_maximalAtlas θ)
  have h : P.Fibre p θ (fun θ => f p θ • F p θ) (fun q =>
      functionIn (preferred p) (chartAt G θ) f q • tensorIn (preferred p) (chartAt G θ) F q) :=
    ⟨h₁.smooth.smul h₂.smooth,fun θ' hθ' => by rw [h₁.value θ' hθ',h₂.value θ' hθ']⟩
  rw [h.dang ϑ hp hθ,h₂.dang ϑ hp hθ,h₁.angular ϑ hp hθ,h₁.value θ (preferred_angle hθ),
    h₂.value θ (preferred_angle hθ)]
  exact LocalOptics.dang_smul (Θ := G) ϑ h₁.smooth hs (mem_point hp hθ)

theorem dang_mulV_screen {S : ℝ × M → A → Form (ℝ × E)} {a : ℝ × M → A → (ℝ × E) →L[ℝ] ℝ}
    (hS : P.ScreenField fun p θ => two (S p θ)) (ha : P.ScreenField fun p θ => one (a p θ)) :
    P.dang₁ p (fun θ => D.mulV p (S p θ) (a p θ)) θ ϑ =
      D.mulV p (P.dang₂ p (S p) θ ϑ) (a p θ) + D.mulV p (S p θ) (P.dang₁ p (a p) θ ϑ) := by
  have h₁ := hS.fibre₂ hp hθ
  have h₂ := ha.fibre₁ hp hθ
  have h : P.Fibre p θ (fun θ => D.mulV p (S p θ) (a p θ)) (fun q => (P.optical p θ).mulV q
      (untwo (tensorIn (preferred p) (chartAt G θ) (fun p θ => two (S p θ)) q))
      (unone (tensorIn (preferred p) (chartAt G θ) (fun p θ => one (a p θ)) q))) := by
    refine ⟨(LocalOptics.screen_mulV hS.screen₂ ha.screen₁).smooth_one,fun θ' hθ' => ?_⟩
    rw [h₁.value θ' hθ',h₂.value θ' hθ',mulV_at (P := P) hp hθ]
    rfl
  rw [h.dang₁ ϑ hp hθ,h₁.dang₂ ϑ hp hθ,h₂.dang₁ ϑ hp hθ,h₁.value θ (preferred_angle hθ),
    h₂.value θ (preferred_angle hθ),mulV_at (P := P) hp hθ,mulV_at (P := P) hp hθ]
  exact LocalOptics.dang_mulV (Θ := G) ϑ hS.screen₂ ha.screen₁ (mem_point hp hθ)

/-- The angular derivative of the contraction of a screen form of rank two. -/
theorem angular_trace {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    angular G (fun θ => D.contract p 0 0 (F p θ) ![]) θ ϑ =
      D.contract p 0 0 (P.dang p (F p) θ ϑ) ![] := by
  have hc : P.ScreenField fun p θ => D.contract p 0 0 (F p θ) := hF.contract 0 0
  have h := hc.smooth.fibre hp hθ
  let L : ((ℝ × E) [×0]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ (fun _ => ℝ × E) ℝ ![]
  have h' : P.Fibre p θ (fun θ => L (D.contract p 0 0 (F p θ))) (fun q =>
      L (tensorIn (preferred p) (chartAt G θ) (fun p θ => D.contract p 0 0 (F p θ)) q)) :=
    ⟨h.smooth.clm L,fun θ' hθ' => congrArg L (h.value θ' hθ')⟩
  have h₀ : (fun θ' => AngularGeometry.pull (P.proj p θ') (D.contract p 0 0 (F p θ'))) =
      fun θ' => D.contract p 0 0 (F p θ') := funext fun θ' => ContinuousMultilinearMap.ext fun m =>
    congrArg (D.contract p 0 0 (F p θ')) (Subsingleton.elim _ _)
  have h₁ : P.dang p (fun θ => D.contract p 0 0 (F p θ)) θ ϑ ![] =
      L (angular G (fun θ => D.contract p 0 0 (F p θ)) θ ϑ) := by
    rw [PositivePhase.dang,h₀]
    exact congrArg (fun m => (angular G (fun θ => D.contract p 0 0 (F p θ)) θ ϑ :
      (ℝ × E) [×0]→L[ℝ] ℝ) m) (Subsingleton.elim _ _)
  rw [← dang_contract hp hθ ϑ hF 0 0,h₁,h.angular ϑ hp hθ]
  exact (h'.angular ϑ hp hθ).trans (Patch.dot_map (Θ := G) ϑ L h.smooth (mem_point hp hθ))

/-! ### The variation of the quadratic term -/

/-- `D_ωτ = tr D_ωχ`. -/
theorem angular_tau : angular G (tau P p) θ ϑ =
    AngularGeometry.trace (D.metric p) (P.dchi p θ ϑ) := by
  have h := angular_trace hp hθ ϑ (chi_screen P)
  have h₀ : (fun θ => D.contract p 0 0 (two (P.jet p θ).chi) ![]) = tau P p :=
    funext fun θ => trace_contract D p _
  rw [h₀] at h
  rw [h,← trace_contract D p,PositivePhase.dchi,PositivePhase.dang₂,two_untwo]

theorem dang_chiHat : P.dang p (fun θ => two (chiHat P p θ)) θ ϑ =
    (P.jet p θ).stf (two (P.dchi p θ ϑ)) := by
  rw [dang_congr hθ ϑ fun θ' hθ' => chiHat_stf P hp hθ',dang_stf hp hθ ϑ (chi_screen P),
    PositivePhase.dchi,PositivePhase.dang₂,two_untwo]

/-- `D_ω𝒬 = ½(D_ωτ)κ - (D_ωχ̂)·κ + ½τD_ωκ - χ̂·D_ωκ`. -/
theorem dang_quad : P.dang₁ p (quad P p) θ ϑ =
    (angular G (tau P p) θ ϑ / 2) • (P.jet p θ).kappa -
      D.mulV p (P.dang₂ p (chiHat P p) θ ϑ) (P.jet p θ).kappa +
      (tau P p θ / 2) • P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ -
      D.mulV p (chiHat P p θ) (P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ) := by
  have h₁ := smul_screen (P := P) (PhaseSlab.joint_tau P) (kappa_screen P)
  have h₂ := mulV_screen (chiHat_screen P) (kappa_screen P)
  have h₃ := dang_smul_screen hp hθ ϑ (PhaseSlab.joint_tau P) (kappa_screen P)
  have h₄ := dang_mulV_screen hp hθ ϑ (chiHat_screen P) (kappa_screen P)
  have h₅ := ScreenField.dang_sub (ScreenField.const_smul h₁ 2⁻¹) h₂ hp hθ ϑ
  have h₆ := dang_const_smul hp hθ ϑ h₁ 2⁻¹
  have h₇ : (fun θ => one (quad P p θ)) = fun θ => (2⁻¹:ℝ) • tau P p θ • one (P.jet p θ).kappa -
      one (D.mulV p (chiHat P p θ) (P.jet p θ).kappa) := by
    funext θ
    rw [quad,map_sub,map_smul]
    module
  rw [PositivePhase.dang₁,h₇,h₅,h₆,h₃,map_sub,map_smul,map_add,map_smul,map_smul,unone_one]
  change (2⁻¹:ℝ) • (angular G (tau P p) θ ϑ • (P.jet p θ).kappa +
    tau P p θ • P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ) -
      P.dang₁ p (fun θ => D.mulV p (chiHat P p θ) (P.jet p θ).kappa) θ ϑ = _
  rw [h₄]
  module

/-! ### Maximality and the bound -/

/-- In a maximal slab `k(N,N) = -tr_γ k_P`. -/
theorem delta_maximal (hm : D.Maximal) : (P.jet p θ).delta =
    -AngularGeometry.trace (D.metric p) (P.jet p θ).eta := by
  obtain ⟨e,h,hproj,hf⟩ := exists_pair (P := P) hp hθ
  have hL := P.laws hp hθ
  have he (a : Index) : (e a).1 = 0 := ((PositivePhase.plane_iff (P := P) hp hθ).mp (h.mem a)).1
  let f : Option Index → E := fun o => o.elim (P.N p θ).2 fun a => (e a).2
  have h₃ (X : E) (Y : ℝ × E) : D.metric p (0,X) Y = D.slice p X Y.2 := by
    rw [PhaseSlab.metric_slice,mul_zero,zero_mul,zero_add]
  have hx (X : E) : ContinuousLinearMap.id ℝ E X = ∑ o, D.slice p X (f o) • f o := by
    have h₁ : (0,X) + D.metric p (0,X) (D.T p) • D.T p -
        D.metric p (0,X) (P.N p θ) • P.N p θ = ∑ a, D.metric p (0,X) (e a) • e a := hproj (0,X)
    have h₄ : D.slice p X (D.T p).2 = 0 := map_zero (D.slice p X)
    simp only [h₃] at h₁
    rw [h₄,zero_smul,add_zero,sub_eq_iff_eq_add] at h₁
    have h₅ := congrArg Prod.snd h₁
    rw [Prod.snd_add,Prod.snd_sum] at h₅
    rw [Fintype.sum_option,add_comm]
    exact h₅
  have hs := (D.riemannian p.1 hp).symm p.2
  have hi := PhaseSlab.slice_invertible (D := D) hp
  have h₁ : D.mean p = D.k p (P.N p θ).2 (P.N p θ).2 + ∑ a, D.k p (e a).2 (e a).2 := by
    rw [NormalSlab.mean,traceL_inverse hi hs,
      AngularGeometry.trace_eq hi hs (Q := .id ℝ E) hx fun _ _ => rfl,Fintype.sum_option]
    rfl
  rw [hm p hp] at h₁
  have hk (X Y : E) : D.k p X Y = (P.jet p θ).k (0,X) (0,Y) := (P.jet_k X Y).symm
  have h₂ (a : Index) : ((0,(e a).2) : ℝ × E) = e a := Prod.ext (he a).symm rfl
  have h₄ : ((0,(P.N p θ).2) : ℝ × E) = P.N p θ := rfl
  simp only [hk,h₂,h₄] at h₁
  have h₅ : AngularGeometry.trace (D.metric p) (P.jet p θ).eta =
      ∑ a, (P.jet p θ).k (e a) (e a) := by
    rw [trace_pair hp hθ h hL.eta_proj_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Jet.eta_apply]
    exact congrArg₂ (fun X Y => (P.jet p θ).k X Y) (hf a) (hf a)
  rw [h₅]
  change (P.jet p θ).k (P.N p θ) (P.N p θ) = _
  linarith

/-- The trace of a screen form costs at most `√2 ≤ 3/2`. -/
theorem trace_le {S : Form (ℝ × E)} (hS : ∀ X Y, S (P.proj p θ X) Y = S X Y) :
    |AngularGeometry.trace (D.metric p) S| ≤ 3 / 2 * P.size p θ (two S) := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := P) hp hθ
  have hn := P.size_nonneg (p := p) (θ := θ) (two S)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [trace_pair hp hθ h hS,mul_pow,h.size_two hp hθ,Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (S (e 0) (e 0) - S (e 1) (e 1)),sq_nonneg (S (e 0) (e 1)),
    sq_nonneg (S (e 1) (e 0)),sq_nonneg (S (e 0) (e 0)),sq_nonneg (S (e 1) (e 1))]

theorem stf_size {T : (ℝ × E) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T) :
    P.size p θ ((P.jet p θ).stf T) ≤ P.size p θ T := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := P) hp hθ
  exact (sq_le_sq₀ (P.size_nonneg _) (P.size_nonneg _)).mp (stf_le hp hθ h hT)

/-- `|D_ωκ| ≤ (5/2)|k_P||A|` in a maximal slab. -/
theorem dang_kappa_le (hm : D.Maximal) :
    P.size p θ (one (P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ)) ≤
      5 / 2 * (P.size p θ (two (P.jet p θ).eta) * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ))) := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have h₁ := h.row_le hp hθ hW (P.jet p θ).eta
  have h₂ := trace_le hp hθ (P := P) (P.laws hp hθ).eta_proj_left
  have h₃ := size_flat hp hθ ((P.plane_proj hp hθ).mpr hW) h
  have h₄ : 0 ≤ √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) := Real.sqrt_nonneg _
  rw [dang_kappa hp hθ ϑ,map_sub,map_smul]
  refine (P.size_sub _ _).trans ?_
  rw [P.size_smul,h₃,delta_maximal hp hθ hm,abs_neg]
  nlinarith [mul_le_mul_of_nonneg_right h₂ h₄]

/-- `|D_ω𝒬| ≤ 5(|D_ωχ||κ| + |χ||k_P||A|)` in a maximal slab. -/
theorem dang_quad_le (hm : D.Maximal) : P.size p θ (one (P.dang₁ p (quad P p) θ ϑ)) ≤
    5 * (P.size p θ (two (P.dchi p θ ϑ)) * P.size p θ (one (P.jet p θ).kappa) +
      P.size p θ (two (P.jet p θ).chi) * P.size p θ (two (P.jet p θ).eta) *
        √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ))) := by
  obtain ⟨e,h,-,-⟩ := exists_pair (P := P) hp hθ
  have hL := P.laws hp hθ
  have k₁ := dang_kappa_le (P := P) hp hθ ϑ hm
  have t₁ := trace_le hp hθ (P := P) (dchi_left hp hθ ϑ)
  have t₂ := trace_le hp hθ (P := P) hL.chi_proj_left
  have hd : AngularGeometry.pull (P.proj p θ) (two (P.dchi p θ ϑ)) = two (P.dchi p θ ϑ) := by
    ext m
    exact (dchi_left hp hθ ϑ _ _).trans (dchi_right hp hθ ϑ _ _)
  have s₁ : P.size p θ (two (P.dang₂ p (chiHat P p) θ ϑ)) ≤ P.size p θ (two (P.dchi p θ ϑ)) := by
    rw [PositivePhase.dang₂,two_untwo,dang_chiHat hp hθ ϑ]
    exact stf_size hp hθ hd
  have s₂ : P.size p θ (two (chiHat P p θ)) ≤ P.size p θ (two (P.jet p θ).chi) := by
    rw [chiHat_stf P hp hθ]
    exact stf_size hp hθ ((chi_screen P).screen p hp θ hθ)
  have p₁ := (form_proj hp hθ ((chiHat_screen P).screen p hp θ hθ)).2
  have p₂ : ∀ X Y, P.dang₂ p (chiHat P p) θ ϑ X (P.proj p θ Y) =
      P.dang₂ p (chiHat P p) θ ϑ X Y := by
    refine (form_proj hp hθ ?_).2
    rw [PositivePhase.dang₂,two_untwo]
    exact (dang_tensor (chiHat_screen P) hθ ϑ).screen p hp
  have m₁ := h.mulV_le hp hθ p₂ (P.jet p θ).kappa
  have m₂ := h.mulV_le hp hθ p₁ (P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ)
  have n₁ := P.size_nonneg (p := p) (θ := θ) (two (P.dchi p θ ϑ))
  have n₂ := P.size_nonneg (p := p) (θ := θ) (one (P.jet p θ).kappa)
  have n₃ := P.size_nonneg (p := p) (θ := θ) (two (P.jet p θ).chi)
  have n₄ := P.size_nonneg (p := p) (θ := θ) (one (P.dang₁ p (fun θ => (P.jet p θ).kappa) θ ϑ))
  have n₅ : 0 ≤ P.size p θ (two (P.jet p θ).eta) * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) :=
    mul_nonneg (P.size_nonneg _) (Real.sqrt_nonneg _)
  rw [dang_quad hp hθ ϑ,angular_tau hp hθ ϑ,map_sub,map_add,map_sub,map_smul,map_smul]
  refine (P.size_sub _ _).trans ((add_le_add_left ((P.size_add _ _).trans (add_le_add_left
    (P.size_sub _ _) _)) _).trans ?_)
  rw [P.size_smul,P.size_smul,abs_div,abs_div,abs_two]
  have q₁ := mul_le_mul_of_nonneg_right t₁ n₂
  have q₂ := mul_le_mul_of_nonneg_right t₂ n₄
  have q₃ := mul_le_mul_of_nonneg_right s₁ n₂
  have q₄ := mul_le_mul_of_nonneg_right s₂ n₄
  have q₅ := mul_le_mul_of_nonneg_left k₁ n₃
  have q₆ := mul_nonneg n₁ n₂
  have q₇ := mul_nonneg n₃ n₅
  change |AngularGeometry.trace (D.metric p) (P.dchi p θ ϑ)| / 2 * _ + _ +
    |AngularGeometry.trace (D.metric p) (P.jet p θ).chi| / 2 * _ + _ ≤ _
  nlinarith

end Curvature.Optical.MassiveShear
