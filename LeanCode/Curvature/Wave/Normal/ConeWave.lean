import Curvature.Wave.Normal.ConeDual
import Curvature.Wave.Normal.ConeZero

/-!
# Weak uniqueness on a cone

Lemma `st:fd160-1:cone-wave`. A distribution with zero wave operator on the open cone, whose
position and first derivatives are continuous local `L²` slice fields with zero traces of the
position and the time derivative, vanishes with all its slices. The proof tests with the solution
of the dual terminal problem, cut off near the base.
-/

open Filter Matrix Metric Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology
noncomputable section

namespace Curvature.Wave.Normal

open Restart.Completed (mulTest mulTest_apply mulDist mulDist_apply test_deriv)

theorem interior_sub {d : ℕ} {l R c : ℝ} {x₀ : Eucl d} :
    (coneInterior l R c x₀ : Set (Point d)) ⊆ Ioo 0 l ×ˢ univ := fun _ h => h.2

/-- A smooth step from 0 to 1 on `[1,2]`, with a bounded derivative supported there. -/
theorem exists_step : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x ≤ 1, θ x = 0) ∧ (∀ x, 2 ≤ x → θ x = 1) ∧
    ∃ M, 0 ≤ M ∧ ∀ x, |deriv θ x| ≤ M ∧ (deriv θ x ≠ 0 → x ∈ Icc (1:ℝ) 2) := by
  have hθ : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (x - 1) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h₀ : ∀ x : ℝ, x ≤ 1 → Real.smoothTransition (x - 1) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₁ : ∀ x : ℝ, 2 ≤ x → Real.smoothTransition (x - 1) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hz : ∀ x : ℝ, deriv (fun x : ℝ => Real.smoothTransition (x - 1)) x ≠ 0 →
      x ∈ Icc (1:ℝ) 2 := by
    intro x hx
    by_contra hn
    refine hx ?_
    rcases not_and_or.mp hn with h | h
    · have he : (fun x : ℝ => Real.smoothTransition (x - 1)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy using h₀ y (le_of_lt hy)
      rw [he.deriv_eq,deriv_const]
    · have he : (fun x : ℝ => Real.smoothTransition (x - 1)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy using h₁ y (le_of_lt hy)
      rw [he.deriv_eq,deriv_const]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp hθ).2.continuous.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by norm_num))
  refine ⟨_,hθ,h₀,h₁,M,hM₀,fun x => ⟨?_,hz x⟩⟩
  by_cases hx : deriv (fun x : ℝ => Real.smoothTransition (x - 1)) x = 0
  · rw [hx,abs_zero]
    exact hM₀
  · exact hM x (hz x hx)

namespace NormalMetric

variable {l R c Λ : ℝ} (N : NormalMetric 0 l Λ) {x₀ : Eucl 3}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Identity

variable (hc : 0 < c) {ψ : Point 3 → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (strip 0 l)) {δ : ℝ}
  (hz : ∀ p ∈ strip 0 l, ψ p ≠ 0 → p.1 ≤ l - δ ∧ ‖p.2 - x₀‖ + c * p.1 ≤ R - 2 * δ)
include hc hψ hz

/-- The test identity: the pairing with the source is a sum of two pairings near the base. -/
theorem cut_identity (f : 𝓓(coneInterior l R c x₀, ℝ)) (hw : ∀ p ∈ strip 0 l, N.wave ψ p = f p)
    (hf : ∀ p, f p ≠ 0 → δ ≤ p.1) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h₀ : ∀ x ≤ 1, θ x = 0)
    (h₁ : ∀ x, 2 ≤ x → θ x = 1) {M C : ℝ} (hM : 0 ≤ M) (hC₀ : 0 ≤ C)
    (hθ' : ∀ x, |deriv θ x| ≤ M ∧ (deriv θ x ≠ 0 → x ∈ Icc (1:ℝ) 2))
    (hC : ∀ p ∈ Icc 0 l ×ˢ closedBall x₀ R, |N.μ p * timeD 0 l ψ p| ≤ C ∧ |N.μ p * ψ p| ≤ C)
    {T : 𝓓'(coneInterior l R c x₀, V)} (hT : N.box interior_sub T = 0) {ε : ℝ} (hε : 0 < ε)
    (hεδ : 2 * ε < δ) : ∃ A B : 𝓓(coneInterior l R c x₀, ℝ),
      ((∀ p, A p ≠ 0 → p.1 ∈ Icc ε (2 * ε) ∧ ‖p.2 - x₀‖ ≤ R - 2 * δ) ∧ ∀ p, |A p| ≤ M * C / ε) ∧
      ((∀ p, B p ≠ 0 → p.1 ∈ Icc ε (2 * ε) ∧ ‖p.2 - x₀‖ ≤ R - 2 * δ) ∧ ∀ p, |B p| ≤ M * C / ε) ∧
      T (mulTest (N.smooth_ρ' interior_sub) f) =
        T A - (∂_{direction (d := 3) 0} T : 𝓓'(coneInterior l R c x₀, V)) B := by
  let O : Opens (Point 3) := coneInterior l R c x₀
  have hO : (O : Set (Point 3)) ⊆ Ioo 0 l ×ˢ univ := interior_sub
  have hOs : ∀ {p}, p ∈ O → p ∈ strip 0 l := fun hp => ⟨Ioo_subset_Icc_self (hO hp).1,mem_univ _⟩
  have hOW : IsOpen (O : Set (Point 3)) := O.isOpen
  have hOp : ∀ {p}, p ∈ O → p ∈ part 0 l (O : Set (Point 3)) := fun hp => ⟨hOs hp,hp⟩
  have hψO : ContDiffOn ℝ ∞ ψ (part 0 l (O : Set (Point 3))) := hψ.mono inter_subset_left
  let χ : ℝ → ℝ := fun q => θ (q / ε)
  have hχ : ContDiff ℝ ∞ χ := hθ.comp (contDiff_id.div_const ε)
  have hχ' : ∀ q, deriv χ q = deriv θ (q / ε) / ε := by
    intro q
    have h := ((hθ.differentiable (by simp) (q / ε)).hasDerivAt).comp q
      ((hasDerivAt_id q).div_const ε)
    exact h.deriv.trans (by ring)
  have hχd : ∀ q, deriv χ q ≠ 0 → q ∈ Icc ε (2 * ε) := by
    intro q hq
    rw [hχ'] at hq
    have h := (hθ' _).2 (fun h => hq (by rw [h,zero_div]))
    exact ⟨by simpa using (le_div_iff₀ hε).mp h.1,(div_le_iff₀ hε).mp h.2⟩
  have hχb : ∀ q, |deriv χ q| ≤ M / ε := by
    intro q
    rw [hχ',abs_div,abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hθ' _).1 hε.le
  -- supports
  let g : Point 3 → ℝ := fun p => ‖p.2 - x₀‖ + c * p.1
  have hg : Continuous g := by fun_prop
  let Z : Set (Point 3) := {p | p.1 ≤ l - δ} ∩ {p | g p ≤ R - 2 * δ}
  have hZ : IsClosed Z :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le hg continuous_const)
  have hψZ : ∀ p ∈ strip 0 l, p ∉ Z → ψ p = 0 := fun p hp hn => by
    by_contra h
    exact hn (hz p hp h)
  have hdZ : ∀ p ∈ strip 0 l, p ∉ Z → timeD 0 l ψ p = 0 := fun p hp hn =>
    (timeD_congr hZ.isOpen_compl (p := p) ⟨hp,hn⟩ (g := fun _ => 0)
      fun q hq => hψZ q hq.1 hq.2).trans (congrFun (derivWithin_const (Icc 0 l) (0:ℝ)) p.1)
  let K : Set (Point 3) := (Icc ε (l - δ) ×ˢ closedBall x₀ R) ∩ Z
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right hZ
  have hball : ∀ {p : Point 3}, 0 ≤ p.1 → p ∈ Z → ‖p.2 - x₀‖ ≤ R - 2 * δ := fun h hp => by
    have h₂ : ‖_ - x₀‖ + c * _ ≤ R - 2 * δ := hp.2
    linarith [mul_nonneg hc.le h]
  have hKO : K ⊆ O := by
    intro p hp
    have h₁ : ε ≤ p.1 := hp.1.1.1
    have h₂ : p.1 ≤ l - δ := hp.2.1
    have h₃ : ‖p.2 - x₀‖ + c * p.1 ≤ R - 2 * δ := hp.2.2
    refine ⟨mem_cone_iff.mpr ⟨⟨by linarith,by linarith⟩,?_⟩,⟨by linarith,by linarith⟩,mem_univ _⟩
    rw [mem_ball,dist_eq_norm]
    linarith
  have hin : ∀ {p}, p ∈ O → p ∈ Z → ε ≤ p.1 → p ∈ K := fun {p} hp hq h =>
    ⟨⟨⟨h,hq.1⟩,mem_closedBall_iff_norm.mpr
      ((hball (hOs hp).1.1 hq).trans (by linarith))⟩,hq⟩
  -- the three tests
  have sψ : ContDiffOn ℝ ∞ ψ O := hψ.mono fun p hp => hOs hp
  have sd : ContDiffOn ℝ ∞ (timeD 0 l ψ) O :=
    (smooth_timeD N.lt hOW hψO).mono fun p hp => hOp hp
  have sμ : ContDiffOn ℝ ∞ (fun p => N.μ p * deriv χ p.1) O := (N.smooth_μ' hO).mul
    ((contDiff_infty_iff_deriv.mp hχ).2.comp contDiff_fst).contDiffOn
  let Φ : 𝓓(O, ℝ) := mkTest O (fun p => χ p.1 • ψ p)
    ((hχ.comp contDiff_fst).contDiffOn.smul sψ) hK hKO fun p hp hn => by
      by_cases h : p ∈ Z
      · have hlt : p.1 < ε := not_le.mp fun h' => hn (hin hp h h')
        change θ (p.1 / ε) • ψ p = 0
        rw [h₀ _ ((div_le_one hε).mpr hlt.le),zero_smul]
      · rw [hψZ p (hOs hp) h,smul_zero]
  have hcut : ∀ v : Point 3 → ℝ, (∀ p ∈ strip 0 l, p ∉ Z → v p = 0) → ∀ p ∈ O, p ∉ K →
      (N.μ p * deriv χ p.1) • v p = 0 := by
    intro v hv p hp hn
    by_cases h : p ∈ Z
    · have hlt : p.1 < ε := not_le.mp fun h' => hn (hin hp h h')
      have h₀ : deriv χ p.1 = 0 := by_contra fun h => absurd (hχd _ h).1 (not_le.mpr hlt)
      rw [h₀,mul_zero,zero_smul]
    · rw [hv p (hOs hp) h,smul_zero]
  let A : 𝓓(O, ℝ) := mkTest O (fun p => (N.μ p * deriv χ p.1) • timeD 0 l ψ p) (sμ.smul sd) hK hKO
    (hcut _ hdZ)
  let B : 𝓓(O, ℝ) := mkTest O (fun p => (N.μ p * deriv χ p.1) • ψ p) (sμ.smul sψ) hK hKO
    (hcut _ hψZ)
  have hsup : ∀ v : Point 3 → ℝ, ∀ φ : 𝓓(O, ℝ), (∀ p ∈ O, φ p = (N.μ p * deriv χ p.1) • v p) →
      (∀ p, φ p ≠ 0 → p ∈ K ∧ p ∈ O) → (∀ p ∈ Icc 0 l ×ˢ closedBall x₀ R, |N.μ p * v p| ≤ C) →
      (∀ p, φ p ≠ 0 → p.1 ∈ Icc ε (2 * ε) ∧ ‖p.2 - x₀‖ ≤ R - 2 * δ) ∧
        ∀ p, |φ p| ≤ M * C / ε := by
    intro v φ hφ hs hv
    refine ⟨fun p hp => ?_,fun p => ?_⟩
    · obtain ⟨hk,ho⟩ := hs p hp
      refine ⟨hχd _ fun h => hp ?_,hball (hOs ho).1.1 hk.2⟩
      rw [hφ p ho,h,mul_zero,zero_smul]
    · by_cases hp : φ p = 0
      · rw [hp,abs_zero]
        positivity
      · obtain ⟨hk,ho⟩ := hs p hp
        have h₁ := hv p ⟨(hOs ho).1,hk.1.2⟩
        rw [hφ p ho,smul_eq_mul,
          show N.μ p * deriv χ p.1 * v p = deriv χ p.1 * (N.μ p * v p) by ring,abs_mul]
        refine (mul_le_mul (hχb _) h₁ (abs_nonneg _) (div_nonneg hM hε.le)).trans (le_of_eq ?_)
        ring
  refine ⟨A,B,hsup _ A (fun p hp => mkTest_apply hp) (fun p hp => mkTest_ne hp) fun p hp =>
    (hC p hp).1,hsup _ B (fun p hp => mkTest_apply hp) (fun p hp => mkTest_ne hp) fun p hp =>
    (hC p hp).2,?_⟩
  -- the operator on the cut off dual solution
  have hflow : N.flowTest hO Φ = mulTest (N.smooth_ρ' hO) f - A -
      (∂_{direction (d := 3) 0} B : 𝓓(O, ℝ)) := by
    refine test_eq fun p hp => ?_
    have e₁ : N.flow Φ p = N.flow (fun q => χ q.1 • ψ q) p :=
      N.flow_congr hOW (fun q hq => mkTest_apply hq.2) (hOp hp)
    have e₂ : χ p.1 • N.flow ψ p = N.ρ p * f p := by
      rw [← N.ρ_wave (hOs hp),hw p (hOs hp)]
      by_cases h : f p = 0
      · rw [h,smul_zero,smul_zero,mul_zero]
      · change θ (p.1 / ε) • _ = _
        rw [h₁ _ ((le_div_iff₀ hε).mpr (by linarith [hf p h])),one_smul,smul_eq_mul]
    have e₃ : (∂_{direction (d := 3) 0} B : 𝓓(O, ℝ)) p =
        timeD 0 l (fun q => (N.μ q * deriv χ q.1) • ψ q) p := by
      rw [test_deriv,← interior_timeD hO hp (B.contDiff.differentiable (by simp) p)]
      exact timeD_congr hOW (hOp hp) fun q hq => mkTest_apply hq.2
    have e₄ : A p = (N.μ p * deriv χ p.1) • timeD 0 l ψ p := mkTest_apply hp
    rw [N.flowTest_apply hO Φ hp,e₁,N.flow_cut hOW hψO hχ (hOp hp),e₂,← e₃,← e₄]
    rfl
  have hzero : T (N.flowTest hO Φ) = 0 := by
    rw [← N.divergence_apply hO,← MetricOn.density_box]
    change mulDist _ (N.box hO T) Φ = 0
    rw [hT,map_zero]
    rfl
  rw [hflow,map_sub,map_sub] at hzero
  rw [Distribution.lineDerivOp_apply_apply,map_neg,sub_neg_eq_add]
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hzero)

end Identity

variable (hc : 0 < c) (hs : ∀ p ∈ cone l R c x₀, ∀ w : Eucl 3, ‖w‖ = 1 →
    N.n p * √(w.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ w.ofLp) ≤ c)
  {T : 𝓓'(coneInterior l R c x₀, V)} (hT : N.box interior_sub T = 0)
  {u q : ConeField l R c x₀ V} (hu : u.Represents T)
  (hq : q.Represents (∂_{direction (d := 3) 0} T : 𝓓'(coneInterior l R c x₀, V)))
  (hu₀ : u.slice ⟨0,le_rfl,N.lt.le⟩ = 0) (hq₀ : q.slice ⟨0,le_rfl,N.lt.le⟩ = 0)
include hc hs hT hu hq hu₀ hq₀

/-- The distribution annihilates every test multiplied by the density. -/
theorem density_pairing (f : 𝓓(coneInterior l R c x₀, ℝ)) :
    T (mulTest (N.smooth_ρ' interior_sub) f) = 0 := by
  obtain ⟨δ,hδ,hm⟩ := f.hasCompactSupport.isCompact.exists_forall_le' (a := (0:ℝ))
    (f := fun p => min (min p.1 (l - p.1)) ((R - (‖p.2 - x₀‖ + c * p.1)) / 3))
    (Continuous.continuousOn (by fun_prop)) fun p hp => by
      have h := f.tsupport_subset hp
      have h₁ := mem_ball.mp (mem_cone_iff.mp h.1).2
      have h₂ : p.1 ∈ Ioo 0 l := h.2.1
      rw [dist_eq_norm] at h₁
      exact lt_min (lt_min h₂.1 (sub_pos.mpr h₂.2)) (by linarith)
  have hf : ∀ p, f p ≠ 0 → δ ≤ p.1 ∧ p.1 ≤ l - δ ∧ ‖p.2 - x₀‖ + c * p.1 ≤ R - 3 * δ := by
    intro p hp
    have h := hm p (subset_tsupport _ hp)
    have h₁ := h.trans (min_le_left _ _)
    have h₂ := h.trans (min_le_right _ _)
    have h₃ := h₁.trans (min_le_left _ _)
    have h₄ := h₁.trans (min_le_right _ _)
    exact ⟨h₃,by linarith,by linarith⟩
  obtain ⟨ψ,hψ,hw,hz⟩ := N.dual_solution hc hs f.contDiff hδ hδ fun p hp => (hf p hp).2
  obtain ⟨θ,hθ,h₀,h₁,M,hM,hθ'⟩ := exists_step
  have hQ : IsCompact (Icc 0 l ×ˢ closedBall x₀ R) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : Icc 0 l ×ˢ closedBall x₀ R ⊆ strip 0 l := prod_mono subset_rfl (subset_univ _)
  have hd : ContDiffOn ℝ ∞ (timeD 0 l ψ) (strip 0 l) :=
    (smooth_timeD N.lt isOpen_univ (hψ.mono inter_subset_left)).mono fun p hp => ⟨hp,mem_univ _⟩
  obtain ⟨C₁,hC₁⟩ := hQ.exists_bound_of_continuousOn
    ((N.smooth_μ.mul hd).continuousOn.mono hsub)
  obtain ⟨C₂,hC₂⟩ := hQ.exists_bound_of_continuousOn
    ((N.smooth_μ.mul hψ).continuousOn.mono hsub)
  set C := max 0 (max C₁ C₂)
  have hC : ∀ p ∈ Icc 0 l ×ˢ closedBall x₀ R,
      |N.μ p * timeD 0 l ψ p| ≤ C ∧ |N.μ p * ψ p| ≤ C := fun p hp =>
    ⟨(hC₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hC₀ : 0 ≤ C := le_max_left _ _
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun e he => ?_)
  obtain ⟨ε₁,hε₁,k₁⟩ := u.small_slab N.lt hc hu hu₀ (show 0 < 2 * δ by linarith)
    (mul_nonneg hM hC₀) (half_pos he)
  obtain ⟨ε₂,hε₂,k₂⟩ := q.small_slab N.lt hc hq hq₀ (show 0 < 2 * δ by linarith)
    (mul_nonneg hM hC₀) (half_pos he)
  have hε : 0 < min (min ε₁ ε₂) δ / 3 := by positivity
  have i₁ := min_le_left (min ε₁ ε₂) δ
  have i₂ := min_le_right (min ε₁ ε₂) δ
  have i₃ := min_le_left ε₁ ε₂
  have i₄ := min_le_right ε₁ ε₂
  obtain ⟨A,B,hA,hB,h⟩ := N.cut_identity hc hψ hz f hw (fun p hp => (hf p hp).1) hθ h₀ h₁ hM hC₀
    hθ' hC hT hε (by linarith)
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  have j₁ := k₁ _ hε (by linarith) A hA.1 hA.2
  have j₂ := k₂ _ hε (by linarith) B hB.1 hB.2
  linarith

theorem cone_distribution : T = 0 := by
  ext f
  have hi : ContDiffOn ℝ ∞ (fun p => (N.ρ p)⁻¹) (coneInterior l R c x₀) :=
    (N.smooth_ρ' interior_sub).inv fun p hp => (N.ρ_pos (sub_strip interior_sub hp)).ne'
  have h := N.density_pairing hc hs hT hu hq hu₀ hq₀ (mulTest hi f)
  rw [test_eq (φ := mulTest (N.smooth_ρ' interior_sub) (mulTest hi f)) (ψ := f) fun p hp => ?_] at h
  · exact h
  · rw [mulTest_apply,mulTest_apply,mul_inv_cancel_left₀ (N.ρ_pos (sub_strip interior_sub hp)).ne']

/-- Lemma `st:fd160-1:cone-wave`, for values in a Banach space, in particular for ℂ. -/
theorem cone_wave [CompleteSpace V] {X : Fin 3 → ConeField l R c x₀ V}
    (hX : ∀ i, (X i).Represents (∂_{direction (d := 3) i.succ} T : 𝓓'(coneInterior l R c x₀, V))) :
    T = 0 ∧ ∀ t, u.slice t = 0 ∧ q.slice t = 0 ∧ ∀ i, (X i).slice t = 0 := by
  have hT₀ : T = 0 := N.cone_distribution hc hs hT hu hq hu₀ hq₀
  have hd (v : Point 3) : (∂_{v} T : 𝓓'(coneInterior l R c x₀, V)) = 0 := by
    rw [hT₀]
    ext f
    rw [Distribution.lineDerivOp_apply_apply]
    rfl
  refine ⟨hT₀,fun t => ⟨u.slice_zero N.lt hc (hT₀ ▸ hu) t,q.slice_zero N.lt hc ?_ t,fun i =>
    (X i).slice_zero N.lt hc ?_ t⟩⟩
  · rw [← hd]
    exact hq
  · rw [← hd]
    exact hX i

end NormalMetric
end Curvature.Wave.Normal
