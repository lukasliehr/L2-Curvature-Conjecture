import Curvature.Wave.Normal.ConeCompare
import Curvature.Wave.Normal.Pull

/-!
# The change of time for distributions

For `st:fd160-1:path-unique`. A test in the time `q = ε(t-s)` becomes a test in the original time
by composition with the affine change of time. This is continuous on tests, so distributions can be
pulled back. The pullback commutes with the spatial partials and the wave operator, and the time
partial gets the factor ε.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Wave.Normal

open Restart.Completed (mulTest mulTest_apply mulDist mulDist_apply test_deriv)

section Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K K' : Compacts V}

/-- Composition of tests supported in K with an affine map. -/
def compSupportedLM (L : V →L[ℝ] V) (c : V) (h : ∀ x ∉ (K' : Set V), L x + c ∉ (K : Set V)) :
    𝓓_{K}(V, ℝ) →ₗ[ℝ] 𝓓_{K'}(V, ℝ) where
  toFun ψ := ⟨fun x => ψ (L x + c),ψ.contDiff.comp (L.contDiff.add contDiff_const),
    fun x hx => ψ.zero_on_compl (h x hx)⟩
  map_add' φ ψ := by
    ext x
    rfl
  map_smul' c ψ := by
    ext x
    rfl

theorem norm_comp_affine (L : V →L[ℝ] V) (c : V) {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun x => ψ (L x + c)) x‖ ≤ ‖L‖ ^ j * ‖iteratedFDeriv ℝ j ψ (L x + c)‖ := by
  have hc : ContDiff ℝ ∞ fun y => ψ (y + c) := hψ.comp (contDiff_id.add contDiff_const)
  have h := L.iteratedFDeriv_comp_right hc x (i := j) (by exact_mod_cast le_top)
  change iteratedFDeriv ℝ j (fun x => ψ (L x + c)) x = _ at h
  rw [h,iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]

/-- Composition with an affine map is continuous on the tests supported in a compact set. -/
def compSupported (L : V →L[ℝ] V) (c : V) (h : ∀ x ∉ (K' : Set V), L x + c ∉ (K : Set V)) :
    𝓓_{K}(V, ℝ) →L[ℝ] 𝓓_{K'}(V, ℝ) where
  toLinearMap := compSupportedLM L c h
  cont := show Continuous (compSupportedLM L c h) by
    refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ V ℝ ⊤ K)
      (ContDiffMapSupportedIn.withSeminorms ℝ V ℝ ⊤ K') _ (.of_real fun j =>
        ⟨{j},‖L‖ ^ j,fun ψ => ?_⟩)
    rw [Finset.sup_singleton]
    change ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K' j (compSupportedLM L c h ψ) ≤
      ‖L‖ ^ j * ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K j ψ
    refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (apply_nonneg _ _)) _ _).mpr fun x _ => ?_
    refine (norm_comp_affine L c ψ.contDiff j x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
      (pow_nonneg (norm_nonneg _) _)

end Affine

section Tests

variable {s ε : ℝ} (hε : ε * ε = 1) {O O' : Opens (Point 3)} (hm : ∀ q ∈ O', tau s ε q ∈ O)

/-- The linear part of the change of time. -/
def timeLinear (ε : ℝ) : Point 3 →L[ℝ] Point 3 :=
  (ε • ContinuousLinearMap.fst ℝ ℝ (Eucl 3)).prod (ContinuousLinearMap.snd ℝ ℝ (Eucl 3))

theorem tau_affine (p : Point 3) : timeLinear ε p + ((s,0) : Point 3) = tau s ε p := by
  refine Prod.ext ?_ (add_zero _)
  change ε * p.1 + s = s + ε * p.1
  ring

include hε hm

omit hε in
theorem image_sub {K : Set (Point 3)} (hK : K ⊆ O') : tau s ε '' K ⊆ O := by
  rintro _ ⟨q,hq,rfl⟩
  exact hm q (hK hq)

omit hm in
theorem image_compl {K : Set (Point 3)} {p : Point 3} (hp : p ∉ tau s ε '' K) :
    tau (-(ε * s)) ε p ∉ K := fun h => hp ⟨_,h,tau_inv hε p⟩

/-- A test in the time q as a test in the time t. -/
def barTest (ψ : 𝓓(O', ℝ)) : 𝓓(O, ℝ) :=
  have hK : IsCompact (tau s ε '' tsupport ψ) :=
    ψ.hasCompactSupport.isCompact.image tau_smooth.continuous
  have hz : ∀ p, p ∉ tau s ε '' tsupport ψ → ψ (tau (-(ε * s)) ε p) = 0 := fun _ hp =>
    image_eq_zero_of_notMem_tsupport (image_compl hε hp)
  ⟨fun p => ψ (tau (-(ε * s)) ε p),ψ.contDiff.comp tau_smooth,HasCompactSupport.intro hK hz,
    (closure_minimal (Function.support_subset_iff'.mpr hz) hK.isClosed).trans
      (image_sub hm ψ.tsupport_subset)⟩

theorem barTest_apply (ψ : 𝓓(O', ℝ)) (p : Point 3) :
    barTest hε hm ψ p = ψ (tau (-(ε * s)) ε p) := rfl

theorem barTest_tau (ψ : 𝓓(O', ℝ)) (q : Point 3) : barTest hε hm ψ (tau s ε q) = ψ q := by
  rw [barTest_apply,tau_inv' hε]

/-- The change of time is continuous on tests. -/
def barCLM : 𝓓(O', ℝ) →L[ℝ] 𝓓(O, ℝ) :=
  TestFunction.limitCLM ℝ (barTest hε hm)
    (fun K hK => (TestFunction.ofSupportedInCLM ℝ
        (K := ⟨tau s ε '' K,K.isCompact.image tau_smooth.continuous⟩) (image_sub hm hK)).comp
      (compSupported (timeLinear ε) ((-(ε * s),0) : Point 3) fun p hp => by
        rw [tau_affine]
        exact image_compl hε hp))
    (fun K hK ψ => by
      ext p
      change ψ (tau (-(ε * s)) ε p) = ψ (timeLinear ε p + ((-(ε * s),0) : Point 3))
      rw [tau_affine])

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pullback of a distribution by the change of time. -/
def pullDist : 𝓓'(O, F) →L[ℝ] 𝓓'(O', F) := (barCLM hε hm).precompCompactConvergenceCLM F

theorem pullDist_apply (T : 𝓓'(O, F)) (ψ : 𝓓(O', ℝ)) :
    pullDist hε hm T ψ = T (barTest hε hm ψ) := rfl

theorem bar_time (ψ : 𝓓(O', ℝ)) : barTest hε hm (∂_{direction (d := 3) 0} ψ : 𝓓(O', ℝ)) =
    ε • (∂_{direction (d := 3) 0} (barTest hε hm ψ) : 𝓓(O, ℝ)) := by
  ext p
  change (∂_{direction (d := 3) 0} ψ : 𝓓(O', ℝ)) (tau (-(ε * s)) ε p) =
    ε * (∂_{direction (d := 3) 0} (barTest hε hm ψ) : 𝓓(O, ℝ)) p
  rw [test_deriv,test_deriv]
  have h₁ : HasFDerivAt (tau (-(ε * s)) ε : Point 3 → Point 3) (timeLinear ε) p := by
    have h := (timeLinear ε).hasFDerivAt (x := p) |>.add_const ((-(ε * s),0) : Point 3)
    exact h.congr_of_eventuallyEq (.of_forall fun q => (tau_affine q).symm)
  have h₂ := (ψ.contDiff.differentiable (by simp) (tau (-(ε * s)) ε p)).hasFDerivAt.comp p h₁
  rw [show fderiv ℝ (barTest hε hm ψ) p = _ from h₂.fderiv]
  have h₃ : timeLinear ε (direction (d := 3) 0) = ε • direction (d := 3) 0 := by
    refine Prod.ext rfl ?_
    change (0 : Eucl 3) = ε • (0 : Eucl 3)
    rw [smul_zero]
  rw [ContinuousLinearMap.comp_apply,h₃,map_smul,smul_eq_mul,← mul_assoc,hε,one_mul]

theorem bar_space (ψ : 𝓓(O', ℝ)) (i : Fin 3) :
    barTest hε hm (∂_{direction (d := 3) i.succ} ψ : 𝓓(O', ℝ)) =
      (∂_{direction (d := 3) i.succ} (barTest hε hm ψ) : 𝓓(O, ℝ)) := by
  ext p
  change (∂_{direction (d := 3) i.succ} ψ : 𝓓(O', ℝ)) (tau (-(ε * s)) ε p) = _
  rw [test_deriv,test_deriv]
  have h₁ : HasFDerivAt (tau (-(ε * s)) ε : Point 3 → Point 3) (timeLinear ε) p := by
    have h := (timeLinear ε).hasFDerivAt (x := p) |>.add_const ((-(ε * s),0) : Point 3)
    exact h.congr_of_eventuallyEq (.of_forall fun q => (tau_affine q).symm)
  have h₂ := (ψ.contDiff.differentiable (by simp) (tau (-(ε * s)) ε p)).hasFDerivAt.comp p h₁
  rw [show fderiv ℝ (barTest hε hm ψ) p = _ from h₂.fderiv]
  have h₃ : timeLinear ε (direction (d := 3) i.succ) = direction (d := 3) i.succ := by
    refine Prod.ext ?_ rfl
    change ε * (0:ℝ) = 0
    rw [mul_zero]
  rw [ContinuousLinearMap.comp_apply,h₃]

theorem pull_time (T : 𝓓'(O, F)) : (∂_{direction (d := 3) 0} (pullDist hε hm T) : 𝓓'(O', F)) =
    ε • pullDist hε hm (∂_{direction (d := 3) 0} T : 𝓓'(O, F)) := by
  ext ψ
  change _ = ε • (∂_{direction (d := 3) 0} T : 𝓓'(O, F)) (barTest hε hm ψ)
  rw [Distribution.lineDerivOp_apply_apply,Distribution.lineDerivOp_apply_apply,map_neg,map_neg,
    pullDist_apply,bar_time,map_smul,smul_neg]

theorem pull_space (T : 𝓓'(O, F)) (i : Fin 3) :
    (∂_{direction (d := 3) i.succ} (pullDist hε hm T) : 𝓓'(O', F)) =
      pullDist hε hm (∂_{direction (d := 3) i.succ} T : 𝓓'(O, F)) := by
  ext ψ
  rw [pullDist_apply,Distribution.lineDerivOp_apply_apply,Distribution.lineDerivOp_apply_apply,
    map_neg,map_neg,pullDist_apply,bar_space]

end Tests

namespace NormalMetric

variable {a b a' b' s ε Λ : ℝ} (N : NormalMetric a b Λ) (h : TimeMap a' b' a b s ε)
  {O O' : Opens (Point 3)} (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ)
  (hO' : (O' : Set (Point 3)) ⊆ Ioo a' b' ×ˢ univ) (hm : ∀ q ∈ O', tau s ε q ∈ O)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem flow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Point 3) :
    N.flow (fun _ => (0 : E)) p = 0 := by
  have h₁ : timeD a b (fun _ : Point 3 => (0 : E)) = fun _ => 0 := funext fun p =>
    congrFun (derivWithin_const (Icc a b) (0 : E)) p.1
  have h₂ (i : Fin 3) : dx (fun _ : Point 3 => (0 : E)) i = fun _ => 0 := funext fun p =>
    deriv_const _ _
  simp only [flow,h₁,h₂,smul_zero,Finset.sum_const_zero,sub_zero]

/-- The change of time commutes with the transpose of the wave operator. -/
theorem bar_flow (ψ : 𝓓(O', ℝ)) : barTest h.sign hm ((N.pull h).flowTest hO'
      (mulTest ((N.pull h).metricOn hO').smooth_inv_density ψ)) =
    N.flowTest hO (mulTest (N.metricOn hO).smooth_inv_density (barTest h.sign hm ψ)) := by
  refine test_eq fun p hp => ?_
  set f : 𝓓(O, ℝ) := mulTest (N.metricOn hO).smooth_inv_density (barTest h.sign hm ψ)
  rw [N.flowTest_apply hO f hp,barTest_apply]
  by_cases hq : tau (-(ε * s)) ε p ∈ O'
  · rw [(N.pull h).flowTest_apply hO' _ hq]
    have hs : tau (-(ε * s)) ε p ∈ strip a' b' := sub_strip hO' hq
    have hf : ContDiffOn ℝ ∞ f (part a b univ) := f.contDiff.contDiffOn
    have he : (⇑(mulTest ((N.pull h).metricOn hO').smooth_inv_density ψ) : Point 3 → ℝ) =
        fun q => f (tau s ε q) := by
      funext q
      change _ = _ * barTest h.sign hm ψ (tau s ε q)
      rw [barTest_tau]
      rfl
    have hw := N.pull_wave h isOpen_univ hf (p := tau (-(ε * s)) ε p) ⟨hs,mem_univ _⟩
    rw [he,← (N.pull h).ρ_wave hs,hw,tau_inv h.sign,← N.ρ_wave (sub_strip hO hp)]
    exact congrArg (fun z => N.ρ z • N.wave f p) (tau_inv h.sign p)
  · rw [test_off _ hq]
    have hK : IsClosed (tau s ε '' tsupport ψ) :=
      (ψ.hasCompactSupport.isCompact.image tau_smooth.continuous).isClosed
    have hp' : p ∉ tau s ε '' tsupport ψ := by
      rintro ⟨q,hq',rfl⟩
      exact hq (by rw [tau_inv' h.sign]; exact ψ.tsupport_subset hq')
    refine (N.flow_zero (E := ℝ) p).symm.trans (N.flow_congr hK.isOpen_compl (fun q hq => ?_)
      ⟨sub_strip hO hp,hp'⟩)
    change 0 = _ * ψ (tau (-(ε * s)) ε q)
    rw [image_eq_zero_of_notMem_tsupport (image_compl h.sign hq.2),mul_zero]

/-- The change of time commutes with the wave operator. -/
theorem pull_box (T : 𝓓'(O, F)) : (N.pull h).box hO' (pullDist h.sign hm T) =
    pullDist h.sign hm (N.box hO T) := by
  ext ψ
  rw [pullDist_apply,box_apply,box_apply,pullDist_apply,N.bar_flow h hO hO' hm]

end NormalMetric
end Curvature.Wave.Normal
