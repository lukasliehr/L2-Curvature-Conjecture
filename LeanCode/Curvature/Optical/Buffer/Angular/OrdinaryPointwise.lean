import Curvature.Optical.Buffer.Angular.OrdinaryFrame

/-!
# Pointwise bounds of the slice lengths

For `st:fd115-1:ordinary`. With `d_Pb = b(ζ-κ)`, `a_P = κ-κ̄`, `δ = (ν+d)/2`, `a_N = (ν-d)/2` and
`∇_XN = χ(X)+k_P(X)` on the section, `∇_NN = κ-ζ`, the lengths of `d_Pb`, `∇b`, `∇τ`, `k`, `𝔞`,
`∇N`, `dc` and `τ` are bounded by those of the screen fields and of the null derivatives.
-/

open Finset IsManifold Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form Lin)
open PhaseSlab (observer vsize)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere)
    {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `|∇f| ≤ |d_Pf| + (|Lf|+|Bf|)/2`. -/
theorem gradient_le {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f) :
    D.length p (D.grad p f) ≤ P.size p θ (one (P.gradP θ f p)) +
      (|diff J f p (P.L p θ)| + |diff J f p (P.B p θ)|) / 2 := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have h := hb.gradient_sq hp hf
  have hN : diff J f p (P.N p θ) = (diff J f p (P.L p θ) - diff J f p (P.B p θ)) / 2 := by
    rw [PositivePhase.L,PositivePhase.B,map_add,map_sub]
    ring
  have h₁ : D.length p (D.grad p f) ≤ P.size p θ (one (P.gradP θ f p)) +
      |diff J f p (P.N p θ)| :=
    root_two_le (P.size_nonneg _) (abs_nonneg _) (by rw [sq_abs]; exact h.le)
  refine h₁.trans (add_le_add le_rfl ?_)
  rw [hN,abs_div,abs_two]
  exact div_le_div_of_nonneg_right (abs_sub _ _) zero_le_two

/-- `|df| ≤ |d_Pf| + |Lf| + |Bf|` for the observer length. -/
theorem differential_le (f : ℝ × Space → ℝ) : PhaseSlab.size D p (one (diff J f p)) ≤
    P.size p θ (one (P.gradP θ f p)) + (|diff J f p (P.L p θ)| + |diff J f p (P.B p θ)|) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  refine root_two_le (P.size_nonneg _) (by positivity) ?_
  rw [hb.differential_sq hp f]
  nlinarith [sq_abs (diff J f p (P.L p θ)),sq_abs (diff J f p (P.B p θ)),
    abs_nonneg (diff J f p (P.L p θ)),abs_nonneg (diff J f p (P.B p θ)),
    mul_nonneg (abs_nonneg (diff J f p (P.L p θ))) (abs_nonneg (diff J f p (P.B p θ)))]

/-- `|τ| ≤ 2|χ|`. -/
theorem tau_le : |PhaseSlab.tau P p θ| ≤ 2 * P.size p θ (two (P.jet p θ).chi) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hf : PhaseSlab.ScreenFrame P p θ (axis b) := by
    refine ⟨fun a => PhaseSlab.mem_iff_proj P hp (mem_univ θ) |>.mpr
      (hb.pair.fix hp (mem_univ θ) a),fun a c => hb.pair.pair a c⟩
  have ht : PhaseSlab.tau P p θ = (P.jet p θ).chi (b 1) (b 1) + (P.jet p θ).chi (b 2) (b 2) := by
    rw [hf.tau hp (mem_univ θ),Fin.sum_univ_two]
    rfl
  have h := hb.screen_two hp (P.jet p θ).chi
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (P.size_nonneg _))
  rw [mul_pow,h,ht]
  nlinarith [sq_nonneg ((P.jet p θ).chi (b 1) (b 1) - (P.jet p θ).chi (b 2) (b 2)),
    sq_nonneg ((P.jet p θ).chi (b 1) (b 2)),sq_nonneg ((P.jet p θ).chi (b 2) (b 1)),
    sq_nonneg ((P.jet p θ).chi (b 1) (b 1)),sq_nonneg ((P.jet p θ).chi (b 2) (b 2))]

/-- `d_Pb = b(ζ-κ)`. -/
theorem gradP_lapse : P.gradP θ (fun q => P.b q θ) p =
    P.b p θ • ((P.jet p θ).zeta - (P.jet p θ).kappa) := by
  rw [gradP_at (comp_b (P := P) (chart_mem_maximalAtlas θ) (preferred_angle (mem_univ θ))) hp
    (mem_univ θ),b_at hp (mem_univ θ),jet_at hp (mem_univ θ)]
  exact LocalOptics.gradP_b (mem_point hp (mem_univ θ))

theorem lapse_slope (hb : P.b p θ ∈ Icc (1/2:ℝ) 2) :
    P.size p θ (one (P.gradP θ (fun q => P.b q θ) p)) ≤
      2 * (P.size p θ (one (P.jet p θ).zeta) + P.size p θ (one (P.jet p θ).kappa)) := by
  have h : one (P.gradP θ (fun q => P.b q θ) p) =
      P.b p θ • (one (P.jet p θ).zeta - one (P.jet p θ).kappa) := by
    rw [gradP_lapse P θ hp,map_smul,map_sub]
  rw [h,P.size_smul,abs_of_nonneg (by linarith [hb.1])]
  exact mul_le_mul hb.2 (P.size_sub _ _) (P.size_nonneg _) zero_le_two

/-- `|𝔞| ≤ |κ| + |κ̄| + |ν| + |d|`. -/
theorem acceleration_le : D.length p (D.grad p P.logn) ≤
    P.size p θ (one (P.jet p θ).kappa) + P.size p θ (one (P.jet p θ).U) +
      (|(P.jet p θ).nu| + |(P.jet p θ).d|) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have h := hb.gradient_sq hp (P.smooth_logn)
  have hg : one (P.gradP θ P.logn p) = one (P.jet p θ).kappa - one (P.jet p θ).U := by
    rw [← map_sub,Jet.U,sub_sub_cancel]
    rfl
  have hN : diff J P.logn p (P.N p θ) = ((P.jet p θ).nu - (P.jet p θ).d) / 2 := by
    rw [Jet.nu,Jet.d]
    change (P.jet p θ).qn = _
    ring
  have h₁ : D.length p (D.grad p P.logn) ≤ P.size p θ (one (P.gradP θ P.logn p)) +
      |diff J P.logn p (P.N p θ)| :=
    root_two_le (P.size_nonneg _) (abs_nonneg _) (by rw [sq_abs]; exact h.le)
  refine h₁.trans (add_le_add (hg ▸ P.size_sub _ _) ?_)
  rw [hN,abs_div,abs_two]
  have := abs_sub (P.jet p θ).nu (P.jet p θ).d
  linarith [abs_nonneg (P.jet p θ).nu,abs_nonneg (P.jet p θ).d]

/-- `|k| ≤ |k_P| + 2|κ| + |ν| + |d|`. -/
theorem second_form_le : PhaseSlab.size D p (two (secondForm D p)) ≤
    P.size p θ (two (P.jet p θ).eta) + (2 * P.size p θ (one (P.jet p θ).kappa) +
      (|(P.jet p θ).nu| + |(P.jet p θ).d|)) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hL := P.laws hp (mem_univ θ)
  have hk (X Y : ℝ × Space) : secondForm D p X Y = (P.jet p θ).k (spatial X) (spatial Y) := rfl
  have h₁ : D.metric p (D.T p) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).1
  have h₂ : D.metric p (D.T p) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).1
  have s₁ : (P.jet p θ).k (b 1) (P.N p θ) = (P.jet p θ).k (P.N p θ) (b 1) := hL.k_symm h₁ hL.TN
  have s₂ : (P.jet p θ).k (b 2) (P.N p θ) = (P.jet p θ).k (P.N p θ) (b 2) := hL.k_symm h₂ hL.TN
  have f₁ : (P.jet p θ).proj (b 1) = b 1 := hb.fix_one hp
  have f₂ : (P.jet p θ).proj (b 2) = b 2 := hb.fix_two hp
  have h := hb.two_sq hp (secondForm D p)
  have h₃ : spatial (P.N p θ) = P.N p θ := Prod.ext rfl rfl
  simp only [Fin.sum_univ_four,hk,hb.spatial_zero,hb.spatial_one hp,hb.spatial_two hp,
    map_zero,zero_apply,hb.normal,h₃,s₁,s₂] at h
  have e₁ := hb.screen_two hp (P.jet p θ).eta
  have e₂ : P.size p θ (one (P.jet p θ).kappa) ^ 2 =
      (P.jet p θ).k (P.N p θ) (b 1) ^ 2 + (P.jet p θ).k (P.N p θ) (b 2) ^ 2 := by
    rw [hb.screen_one hp,Jet.kappa_apply,Jet.kappa_apply,f₁,f₂]
    rfl
  simp only [Jet.eta_apply,f₁,f₂] at e₁
  have hN : (P.jet p θ).k (P.N p θ) (P.N p θ) = ((P.jet p θ).nu + (P.jet p θ).d) / 2 := by
    rw [Jet.nu,Jet.d]
    change (P.jet p θ).delta = _
    ring
  have hn := P.size_nonneg (p := p) (θ := θ) (one (P.jet p θ).kappa)
  have hd : |((P.jet p θ).nu + (P.jet p θ).d) / 2| ≤ |(P.jet p θ).nu| + |(P.jet p θ).d| := by
    rw [abs_div,abs_two]
    linarith [abs_add_le (P.jet p θ).nu (P.jet p θ).d,abs_nonneg ((P.jet p θ).nu + (P.jet p θ).d),
      abs_nonneg (P.jet p θ).nu,abs_nonneg (P.jet p θ).d]
  refine root_two_le (P.size_nonneg _) (by positivity) ?_
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,← hN] at hd'
  have hq : PhaseSlab.size D p (two (secondForm D p)) ^ 2 =
      P.size p θ (two (P.jet p θ).eta) ^ 2 + 2 * P.size p θ (one (P.jet p θ).kappa) ^ 2 +
        (P.jet p θ).k (P.N p θ) (P.N p θ) ^ 2 := by
    rw [h,e₁,e₂]
    ring
  rw [hq]
  nlinarith [mul_nonneg hn (add_nonneg (abs_nonneg (P.jet p θ).nu) (abs_nonneg (P.jet p θ).d)),
    sq_nonneg (P.size p θ (one (P.jet p θ).kappa))]

end Curvature.Optical.Buffer
