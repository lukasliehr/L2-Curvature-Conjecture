import Curvature.Restart.Completed.Annular.Extension

/-!
# Bounds for the derivatives of a phase integrand

Second step of `st:fm149-1:parametric`. On a compact parameter set the derivative of order `k` of
`e^{iλV}A` is at most `C(1+λ)^k`, uniformly in the angle, by the composition and product bounds for
iterated derivatives. The derivatives are continuous in the frequency off the origin.
-/

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Nat Topology
noncomputable section

namespace Curvature.Restart.Completed.Annular

open Angular (Sphere)
open Initial.Differentiate (unit unit_apply)
open Sobolev (Domain)

/-- The integrand `e^{iλu(x,ω)}a(x,ω)g(ξ)` with `λ = |ξ|` and `ω = ξ/|ξ|`, zero at the origin. -/
def integrand {X : Type*} (u : X × Sphere → ℝ) (a : X × Sphere → ℂ) (g : Domain 3 → ℂ) (x : X)
    (ξ : Domain 3) : ℂ :=
  if ξ = 0 then 0 else
    Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u (x,unit ξ) : ℂ)) * a (x,unit ξ) * g ξ

/-- On ℝ³ this is the integrand of the spatial phase integrals. -/
theorem integrand_eq (u : Domain 3 × Sphere → ℝ) (a : Domain 3 × Sphere → ℂ) (g : Domain 3 → ℂ) :
    integrand u a g = Initial.Differentiate.integrand u a g := rfl

/-- The phase integral. -/
def phaseIntegral {X : Type*} (u : X × Sphere → ℝ) (a : X × Sphere → ℂ) (g : Domain 3 → ℂ)
    (x : X) : ℂ := ∫ ξ, integrand u a g x ξ

/-- The factor of the integrand which depends on the parameter. -/
def kernel {X : Type*} (V : X × Sphere → ℝ) (A : X × Sphere → ℂ) (ξ : Domain 3) (x : X) : ℂ :=
  Complex.exp (Complex.I * ((‖ξ‖ * V (x,unit ξ) : ℝ) : ℂ)) * A (x,unit ξ)

theorem integrand_kernel {X : Type*} (V : X × Sphere → ℝ) (A : X × Sphere → ℂ)
    (g : Domain 3 → ℂ) {ξ : Domain 3} (hξ : ξ ≠ 0) :
    (fun x => integrand V A g x ξ) = g ξ • kernel V A ξ := by
  funext x
  rw [integrand,if_neg hξ,Pi.smul_apply,kernel,smul_eq_mul,mul_comm (g ξ),Complex.ofReal_mul,
    ← mul_assoc]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set E}

theorem unit_sphere (θ : Sphere) : unit θ.val = θ := by
  have h : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  apply Subtype.ext
  rw [unit_apply (norm_ne_zero_iff.mp (h ▸ one_ne_zero)),h,inv_one,one_smul]

/-- The section at a fixed angle. -/
theorem slice_contDiff {V : E × Sphere → F} (hV : ContMDiff (𝓘(ℝ,E).prod (𝓡 2)) 𝓘(ℝ,F) ∞ V)
    (θ : Sphere) : ContDiff ℝ ∞ fun y => V (y,θ) :=
  (hV.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

/-- Parameter derivatives are bounded on a compact set, uniformly in the angle. -/
theorem angular_bound (hK : IsCompact K) {V : E × Sphere → F}
    (hV : ContMDiff (𝓘(ℝ,E).prod (𝓡 2)) 𝓘(ℝ,F) ∞ V) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ∀ θ : Sphere,
      ‖iteratedFDeriv ℝ i (fun y => V (y,θ)) x‖ ≤ C := by
  have h (i : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ∀ θ : Sphere,
      ‖iteratedFDeriv ℝ i (fun y => V (y,θ)) x‖ ≤ C := by
    have hc := partial_continuousOn (isOpen_univ.prod isClosed_singleton.isOpen_compl)
      (frequency_smooth hV) (j := i) (m := ⊤) le_top
    have hs : K ×ˢ sphere (0 : Domain 3) 1 ⊆ univ ×ˢ {0}ᶜ := prod_mono (subset_univ _)
      fun ξ hξ h => by simp [mem_singleton_iff.mp h] at hξ
    obtain ⟨C,hC⟩ := (hK.prod (isCompact_sphere (0 : Domain 3) 1)).exists_bound_of_continuousOn
      (hc.mono hs)
    refine ⟨C,fun x hx θ => ?_⟩
    have := hC (x,θ.val) ⟨hx,θ.2⟩
    simpa only [unit_sphere] using this
  choose C hC using h
  refine ⟨1 + ∑ i ∈ Finset.range (n+1), |C i|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),fun i hi x hx θ => ?_⟩
  refine (hC i x hx θ).trans ((le_abs_self _).trans ?_)
  refine (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
  exact le_add_of_nonneg_left zero_le_one

theorem exponential_derivative (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => Complex.exp (Complex.I * s)) =
      fun s : ℝ => Complex.I ^ n * Complex.exp (Complex.I * s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    have h : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s))
        (Complex.exp (Complex.I * s) * (Complex.I * 1)) s :=
      ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).cexp
    rw [(h.const_mul _).deriv]
    ring

theorem exponential_norm (n : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s : ℝ => Complex.exp (Complex.I * s)) s‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,exponential_derivative,norm_mul,norm_pow,
    Complex.norm_I,one_pow,one_mul,Complex.norm_exp_I_mul_ofReal]

theorem exponential_smooth {n : ℕ∞ω} : ContDiff ℝ n fun s : ℝ => Complex.exp (Complex.I * s) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

section Kernel

variable {V : E × Sphere → ℝ} {A : E × Sphere → ℂ}
    (hV : ContMDiff (𝓘(ℝ,E).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ V)
    (hA : ContMDiff (𝓘(ℝ,E).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ A)
include hV hA

theorem kernel_smooth (ξ : Domain 3) : ContDiff ℝ ∞ (kernel V A ξ) :=
  (exponential_smooth.comp (contDiff_const.mul (slice_contDiff hV _))).mul (slice_contDiff hA _)

theorem kernel_joint :
    ContDiffOn ℝ ∞ (fun w : E × Domain 3 => kernel V A w.2 w.1) (univ ×ˢ {0}ᶜ) := by
  have hn : ContDiffOn ℝ ∞ (fun w : E × Domain 3 => ‖w.2‖) (univ ×ˢ {0}ᶜ) :=
    contDiff_snd.contDiffOn.norm ℝ fun w hw => hw.2
  exact (exponential_smooth.comp_contDiffOn (hn.mul (frequency_smooth hV))).mul
    (frequency_smooth hA)

/-- The derivative of order `k` costs at most `(1+λ)^k` on a compact parameter set. -/
theorem kernel_bound (hK : IsCompact K) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : Domain 3), ∀ x ∈ K,
    ‖iteratedFDeriv ℝ k (kernel V A ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨M,hM,hVb⟩ := angular_bound hK hV k
  obtain ⟨N,hN,hAb⟩ := angular_bound hK hA k
  refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (i ! * M ^ i) * N,
    Finset.sum_nonneg fun i _ => by positivity,fun ξ x hx => ?_⟩
  have h₀ : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have h₁ : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right h₀
  have hp := slice_contDiff hV (unit ξ)
  have hs : ContDiff ℝ ∞ fun y => ‖ξ‖ * V (y,unit ξ) := contDiff_const.mul hp
  have he (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * ((‖ξ‖ * V (y,unit ξ) : ℝ) : ℂ))) x‖ ≤
        i ! * M ^ i * (1 + ‖ξ‖) ^ k := by
    have hd (l : ℕ) (hl : 1 ≤ l) (hli : l ≤ i) :
        ‖iteratedFDeriv ℝ l (fun y => ‖ξ‖ * V (y,unit ξ)) x‖ ≤ ((1 + ‖ξ‖) * M) ^ l := by
      have hc : iteratedFDeriv ℝ l (fun y => ‖ξ‖ * V (y,unit ξ)) x =
          ‖ξ‖ • iteratedFDeriv ℝ l (fun y => V (y,unit ξ)) x :=
        iteratedFDeriv_const_smul_apply' (a := ‖ξ‖) (f := fun y => V (y,unit ξ))
          (hp.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [hc,norm_smul,norm_norm]
      have hb := hVb l (hli.trans hi) x hx (unit ξ)
      refine (mul_le_mul (le_add_of_nonneg_left zero_le_one) hb (norm_nonneg _)
        (zero_le_one.trans h₁)).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h₁ hM) ?_)
      exact Nat.one_le_iff_ne_zero.mp hl
    have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := ∞) exponential_smooth hs
      (n := i) (by exact_mod_cast le_top) x (C := 1) (D := (1 + ‖ξ‖) * M)
      (fun l _ => (exponential_norm l _).le) hd
    refine h.trans ?_
    rw [mul_one,mul_pow,mul_comm ((1 + ‖ξ‖) ^ i),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hi) (by positivity)
  refine (norm_iteratedFDeriv_mul_le (N := ∞) (exponential_smooth.comp hs)
    (slice_contDiff hA (unit ξ)) x (n := k) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hb := mul_le_mul (he i hi') (hAb (k-i) (Nat.sub_le _ _) x hx (unit ξ)) (norm_nonneg _)
    (by positivity)
  calc _ = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (fun y => Complex.exp
          (Complex.I * ((‖ξ‖ * V (y,unit ξ) : ℝ) : ℂ))) x‖ *
            ‖iteratedFDeriv ℝ (k-i) (fun y => A (y,unit ξ)) x‖) := mul_assoc _ _ _
    _ ≤ (k.choose i : ℝ) * (i ! * M ^ i * (1 + ‖ξ‖) ^ k * N) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = _ := by ring

/-- With the moments through order `m` the integrand is dominated through order `m`. -/
theorem integrand_dominated (hK : IsCompact K) {O : Set E} (hOK : O ⊆ K) {m : ℕ∞}
    {g : Domain 3 → ℂ}
    (hg : ∀ j : ℕ, (j:ℕ∞) ≤ m → Integrable (fun ξ => (1 + ‖ξ‖) ^ j • g ξ) volume) :
    Dominated volume O m (integrand V A g) := by
  have h₀ : ∀ᵐ ξ : Domain 3, ξ ≠ 0 := by simp [ae_iff]
  have hd {ξ : Domain 3} (hξ : ξ ≠ 0) (j : ℕ) (x : E) :
      iteratedFDeriv ℝ j (fun z => integrand V A g z ξ) x =
        g ξ • iteratedFDeriv ℝ j (kernel V A ξ) x := by
    rw [integrand_kernel V A g hξ]
    exact iteratedFDeriv_const_smul_apply
      ((kernel_smooth hV hA ξ).of_le (by exact_mod_cast le_top)).contDiffAt
  have hm : AEStronglyMeasurable g volume := by
    simpa using (hg 0 (by simp)).1
  refine ⟨h₀.mono fun ξ hξ => ?_,fun j hj x hx => ?_,fun j hj => ?_⟩
  · rw [integrand_kernel V A g hξ]
    exact ((kernel_smooth hV hA ξ).const_smul (g ξ)).contDiffOn.of_le (by exact_mod_cast le_top)
  · have hc := partial_continuousOn (isOpen_univ.prod isClosed_singleton.isOpen_compl)
      (kernel_joint hV hA) (j := j) (m := ⊤) le_top
    have hs : ContinuousOn (fun ξ : Domain 3 => iteratedFDeriv ℝ j (kernel V A ξ) x) {0}ᶜ :=
      hc.comp (f := fun ξ : Domain 3 => (x,ξ)) (by fun_prop) fun ξ hξ => ⟨mem_univ _,hξ⟩
    have hs' := hs.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rw [Measure.restrict_eq_self_of_ae_mem (s := ({0}ᶜ : Set (Domain 3))) h₀] at hs'
    exact (hm.smul hs').congr (h₀.mono fun ξ hξ => (hd hξ j x).symm)
  · obtain ⟨C,hC,hb⟩ := kernel_bound hV hA hK j
    refine ⟨fun ξ => C * ‖(1 + ‖ξ‖) ^ j • g ξ‖,(hg j hj).norm.const_mul C,
      h₀.mono fun ξ hξ x hx => ?_⟩
    change _ ≤ C * ‖(1 + ‖ξ‖) ^ j • g ξ‖
    rw [hd hξ,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ‖g ξ‖ * (C * (1 + ‖ξ‖) ^ j) :=
          mul_le_mul_of_nonneg_left (hb ξ x (hOK hx)) (norm_nonneg _)
      _ = _ := by ring

end Kernel

end Curvature.Restart.Completed.Annular
