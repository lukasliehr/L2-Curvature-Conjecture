import Curvature.Coulomb.Window.EquivalentNorm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The implicit function theorem at a contraction

For Lemma `st:fd043-1:window-implicit`. Let `Ψ(p₀,v) = v - F(v)`, where `F` is Lipschitz with a
constant `q < 1` for an equivalent norm on a ball that contains the fixed point `v₀` in its
interior. Then the partial derivative of `Ψ` at `(p₀,v₀)` is invertible and the equation
`Ψ(p,v) = 0` has a smooth solution `v = M(p)` near `p₀` with `M(p₀) = v₀`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Coulomb

open Window (EquivalentNorm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (N : EquivalentNorm V)

/-- The derivative of a Lipschitz map satisfies the Lipschitz bound. -/
theorem lipschitz_derivative {F : V → V} {T : V →L[ℝ] V} {v₀ : V} {r q : ℝ}
    (hT : HasFDerivAt F T v₀) (hr : N.size v₀ < r)
    (hL : ∀ v w, N.size v ≤ r → N.size w ≤ r → N.size (F v - F w) ≤ q * N.size (v - w)) (h : V) :
    N.size (T h) ≤ q * N.size h := by
  have ht := (N.continuous.tendsto _).comp (hT.hasLineDerivAt h).tendsto_slope_zero
  refine le_of_tendsto ht ?_
  have hc : Continuous fun t : ℝ => N.size (v₀ + t • h) := N.continuous.comp (by fun_prop)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), N.size (v₀ + t • h) < r :=
    (hc.tendsto 0).eventually_lt_const (by simpa using hr)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
  have hl := hL (v₀ + t • h) v₀ ht.le hr.le
  rw [add_sub_cancel_left, N.smul] at hl
  rw [Function.comp_apply, N.smul, abs_inv]
  have hp : 0 < |t| := abs_pos.mpr h0
  calc |t|⁻¹ * N.size (F (v₀ + t • h) - F v₀) ≤ |t|⁻¹ * (q * (|t| * N.size h)) := by gcongr
    _ = q * N.size h := by field_simp

/-- The identity minus a contraction in an equivalent norm is invertible. -/
theorem invertible_of_contraction [CompleteSpace V] {T : V →L[ℝ] V} {q : ℝ} (hq : 0 ≤ q)
    (hq₁ : q < 1) (hT : ∀ h, N.size (T h) ≤ q * N.size h) :
    (ContinuousLinearMap.id ℝ V - T).IsInvertible := by
  have hn : ‖N.conj N T‖ < 1 := (N.conj_norm_le N hq hT).trans_lt hq₁
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hn
  refine ⟨(N.equiv.symm.trans (ContinuousLinearEquiv.unitsEquiv ℝ N.Space u)).trans N.equiv, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  change N.equiv ((u : N.Space →L[ℝ] N.Space) (N.equiv.symm x)) = x - T x
  rw [hu]
  change N.equiv (N.equiv.symm x - N.conj N T (N.equiv.symm x)) = _
  rw [map_sub, N.conj_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The smooth solution of the implicit equation near a fixed point. -/
theorem implicit_solution [CompleteSpace V] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {Ψ : P × V → V} {F : V → V} {p₀ : P} {v₀ : V} {r q : ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hF : ∀ v, Ψ (p₀, v) = v - F v) (h₀ : v₀ = F v₀) (hr : N.size v₀ < r)
    (hq : 0 ≤ q) (hq₁ : q < 1)
    (hL : ∀ v w, N.size v ≤ r → N.size w ≤ r → N.size (F v - F w) ≤ q * N.size (v - w)) :
    ∃ M : P → V, ContDiffAt ℝ ∞ M p₀ ∧ M p₀ = v₀ ∧ ∀ᶠ p in 𝓝 p₀, Ψ (p, M p) = 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasFDerivAt Ψ (fderiv ℝ Ψ (p₀, v₀)) (p₀, v₀) :=
    (hΨ.differentiable hn (p₀, v₀)).hasFDerivAt
  have hv : HasFDerivAt (fun v => Ψ (p₀, v))
      (fderiv ℝ Ψ (p₀, v₀) ∘L ContinuousLinearMap.inr ℝ P V) v₀ :=
    hd.comp v₀ (hasFDerivAt_prodMk_right p₀ v₀)
  set A := fderiv ℝ Ψ (p₀, v₀) ∘L ContinuousLinearMap.inr ℝ P V with hA
  have hT : HasFDerivAt F (ContinuousLinearMap.id ℝ V - A) v₀ := by
    refine ((hasFDerivAt_id v₀).sub hv).congr_of_eventuallyEq (.of_forall fun v => ?_)
    change F v = v - Ψ (p₀, v)
    rw [hF, sub_sub_cancel]
  have hi : A.IsInvertible := by
    have h := invertible_of_contraction N hq hq₁ (lipschitz_derivative N hT hr hL)
    rwa [sub_sub_cancel] at h
  have hc : ContDiffAt ℝ ∞ Ψ (p₀, v₀) := hΨ.contDiffAt
  refine ⟨hc.implicitFunction hn hi, hc.contDiffAt_implicitFunction hn hi,
    hc.implicitFunction_apply_self hn hi, ?_⟩
  refine (hc.eventually_apply_implicitFunction hn hi).mono fun p hp => hp.trans ?_
  rw [hF, ← h₀, sub_self]

end Curvature.Coulomb
