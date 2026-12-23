import Curvature.Strategy.Provisional.ScreenJets.Values

/-!
# The Cartesian entries of the curvature and of the first jets

For Lemma `st:fd152-3:screen-jets`. A projected slice vector of Euclidean length at most one has
metric length at most `N²`. Cauchy's inequality bounds the curvature components, the Riccati and the
torsion equations bound the derivatives of `χ` and `ζ` along `L`, and the slice rule bounds the
section derivatives. No derivative of the curvature enters.
-/

open Finset Module Set
open scoped ContDiff Manifold
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets.PointBound

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL nablaP nablaP_apply betaBar axis)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (vsize vsize_slice)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ} {x : Space}
    {Λ N a A : ℝ} (h : PointBound T σ θ t x Λ N a)
include h

/-- The projection of a vector of length at most one has length at most `N`. -/
theorem screen_value {v : Space} (hv : ‖v‖ ≤ 1) : ‖screen (coefficients T σ θ t x) v‖ ≤ N :=
  ((screen (coefficients T σ θ t x)).le_opNorm v).trans
    ((mul_le_mul h.zeroth_le.2.2.2.2 hv (norm_nonneg _) (zero_le_one.trans h.one_le)).trans_eq
      (mul_one N))

variable (ht : t ∈ Icc 0 S)
include ht

theorem vsize_proj {v : Space} (hv : ‖v‖ ≤ 1) :
    vsize T.slab (t,x) ((T.phase σ).proj (t,x) θ (0,v)) ≤ N^2 := by
  have hN := h.one_le
  have h₀ : 0 ≤ N := zero_le_one.trans hN
  rw [phase_proj T σ θ ht x v,vsize_slice T.slab (p := (t,x)) ht]
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg N,(h.upper _).trans ?_⟩
  calc
    _ ≤ N*N^2 := mul_le_mul h.le (pow_le_pow_left₀ (norm_nonneg _) (h.screen_value hv) 2)
      (sq_nonneg _) h₀
    _ = N^3 := by ring
    _ ≤ N^4 := pow_le_pow_right₀ hN (by norm_num)
    _ = _ := by ring

/-- The bounds of the curvature components before the absorption. -/
theorem curvature_value {v w : Space} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |(T.phase σ).alpha (t,x) θ (0,v) (0,w)| ≤ 2*(N^4*a) ∧
      |(T.phase σ).beta (t,x) θ (0,v)| ≤ 2*(N^2*a) ∧ |(T.phase σ).rho (t,x) θ| ≤ a ∧
      |betaBar (T.phase σ) (t,x) θ (0,v)| ≤ 2*(N^2*a) := by
  have hc : curvatureLength T t x ≤ a := h.curvature
  obtain ⟨h₁,h₂,h₃,h₄⟩ := components_le (T.phase σ) (p := (t,x)) ht (mem_univ θ)
    (h.vsize_proj ht hv) (h.vsize_proj ht hw)
  have hN : 0 ≤ N := zero_le_one.trans h.one_le
  refine ⟨h₁.trans ?_,h₂.trans ?_,h₃.trans hc,h₄.trans ?_⟩
  · calc
      _ ≤ 2*(N^2)^2*a := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  all_goals
    calc
      _ ≤ 2*N^2*a := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring

theorem sigma_value (o : T.slab.Oriented) : |(T.phase σ).sigma o (t,x) θ| ≤ a :=
  (sigma_le (T.phase σ) (p := (t,x)) ht (mem_univ θ) T.vacuum o).trans h.curvature

variable (ha : a ≤ A)
include ha

theorem nablaL_chi_value {v w : Space} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |nablaL (T.phase σ) θ (fun q => T.chi σ q θ) (t,x) ![(0,v),(0,w)]| ≤ 6*N^5*(1+A)*a := by
  have hc := h.c_nonneg
  have h₁ := h.mul_value ht (X := (0,v)) (Y := (0,w)) hv hw
  have h₂ := (h.curvature_value ht hv hw).1
  have h₃ : |((T.phase σ).jet (t,x) θ).d * ((T.phase σ).jet (t,x) θ).chi (0,v) (0,w)| ≤
      N^3*a^2 := by
    rw [abs_mul,(jet_defect T σ θ ht x).1]
    have h₄ : |((T.phase σ).jet (t,x) θ).chi (0,v) (0,w)| ≤ N*a := by
      refine (h.chi_value ht (0,v) (0,w)).trans ?_
      calc
        _ ≤ N*a*1*1 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (N*a)*(N*a) := mul_le_mul h.first_le.2.2.2.2.1 h₄ (abs_nonneg _) hc
      _ = N^2*a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by norm_num))
        (sq_nonneg a)
  rw [nablaL_chi T σ θ ht x]
  refine absorb h.one_le h.nonneg ha (i := 4) (j := 3) (by norm_num) (by norm_num) (c := 2) (d := 3)
    (by norm_num) (by norm_num) ?_
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ?_ h₃)) h₂).trans
    (b := 2*(N^3*a^2) + N^3*a^2 + 2*(N^4*a)) ?_)
  · rw [abs_neg]
    exact h₁
  · linarith

theorem nablaL_zeta_value {v : Space} (hv : ‖v‖ ≤ 1) :
    |nablaL (T.phase σ) θ (fun q => T.zeta σ q θ) (t,x) ![(0,v)]| ≤ 6*N^5*(1+A)*a := by
  have h₁ := h.mulV_value ht (X := (0,v)) hv
  have h₂ := (h.curvature_value ht hv hv).2.1
  rw [nablaL_zeta T σ θ ht x]
  refine absorb h.one_le h.nonneg ha (i := 2) (j := 3) (by norm_num) (by norm_num) (c := 2) (d := 4)
    (by norm_num) (by norm_num) ?_
  refine (abs_sub _ _).trans ((add_le_add ?_ h₂).trans_eq (add_comm _ _))
  rw [abs_neg]
  exact h₁

/-- The entries of the section derivative of `χ`. -/
theorem nablaP_chi_value (I : Fin 3 → Fin 3) :
    |entry axis (nablaP (T.phase σ) θ (fun q => T.chi σ q θ) (t,x)) I| ≤ 6*N^5*(1+A)*a := by
  have hc := h.c_nonneg
  have hN : 0 ≤ N := zero_le_one.trans h.one_le
  let v (i : Fin 3) : Space := (axis i).2
  have hv' := h.screen_value (v := v (I 0)) (axis_norm _)
  have hy' := h.screen_value (v := v (I 1)) (axis_norm _)
  have hz' := h.screen_value (v := v (I 2)) (axis_norm _)
  have e₀ : axis (I 0) = (0,v (I 0)) := rfl
  have e₁ : axis ∘ Fin.tail I = (![(0,v (I 1)),(0,v (I 2))] : Fin 2 → ℝ × Space) :=
    funext fun i => by fin_cases i <;> rfl
  rw [entry_cons,nablaP_apply,e₀,e₁,phase_proj T σ θ ht x,DP_chi T σ θ ht x]
  set v' := screen (coefficients T σ θ t x) (v (I 0))
  set y' := screen (coefficients T σ θ t x) (v (I 1))
  set z' := screen (coefficients T σ θ t x) (v (I 2))
  have hΓ {u : Space} (hu : ‖u‖ ≤ N) : ‖connection (state T σ θ t x) v' u‖ ≤ N^3*a :=
    ((connection (state T σ θ t x)).le_opNorm₂ v' u).trans (by
      calc
        _ ≤ (N*a)*N*N := by
          gcongr
          exact h.first_le.1
        _ = _ := by ring)
  have h₁ : |fderiv ℝ (fun y => chi (state T σ θ t y)) x v' y' z'| ≤ N^4*a := by
    refine (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fun y => chi (state T σ θ t y)) x v')
      y' z').trans ?_
    calc
      _ ≤ ((N*a)*N)*N*N := by
        gcongr
        exact ((fderiv ℝ (fun y => chi (state T σ θ t y)) x).le_opNorm v').trans
          (mul_le_mul (h.dfirst_le ht).1 hv' (norm_nonneg _) hc)
      _ = _ := by ring
  have h₂ : |chi (state T σ θ t x) (connection (state T σ θ t x) v' y') z'| ≤ N^5*a^2 :=
    ((chi (state T σ θ t x)).le_opNorm₂ _ _).trans (by
      calc
        _ ≤ (N*a)*(N^3*a)*N :=
          mul_le_mul (mul_le_mul h.first_le.2.1 (hΓ hy') (norm_nonneg _) hc) hz' (norm_nonneg _)
            (mul_nonneg hc ((norm_nonneg _).trans (hΓ hy')))
        _ = _ := by ring)
  have h₃ : |chi (state T σ θ t x) y' (connection (state T σ θ t x) v' z')| ≤ N^5*a^2 :=
    ((chi (state T σ θ t x)).le_opNorm₂ _ _).trans (by
      calc
        _ ≤ (N*a)*N*(N^3*a) := by
          gcongr
          · exact h.first_le.2.1
          · exact hΓ hz'
        _ = _ := by ring)
  refine absorb h.one_le h.nonneg ha (i := 4) (j := 5) (by norm_num) (by norm_num) (c := 1) (d := 2)
    (by norm_num) (by norm_num) ?_
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  ring

/-- The entries of the section derivative of `ζ`. -/
theorem nablaP_zeta_value (I : Fin 2 → Fin 3) :
    |entry axis (nablaP (T.phase σ) θ (fun q => T.zeta σ q θ) (t,x)) I| ≤ 6*N^5*(1+A)*a := by
  have hc := h.c_nonneg
  have hN : 0 ≤ N := zero_le_one.trans h.one_le
  let v (i : Fin 3) : Space := (axis i).2
  have hv' := h.screen_value (v := v (I 0)) (axis_norm _)
  have hy' := h.screen_value (v := v (I 1)) (axis_norm _)
  have e₀ : axis (I 0) = (0,v (I 0)) := rfl
  have e₁ : axis ∘ Fin.tail I = (![(0,v (I 1))] : Fin 1 → ℝ × Space) :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [entry_cons,nablaP_apply,e₀,e₁,phase_proj T σ θ ht x,DP_zeta T σ θ ht x]
  set v' := screen (coefficients T σ θ t x) (v (I 0))
  set y' := screen (coefficients T σ θ t x) (v (I 1))
  have h₁ : |fderiv ℝ (fun y => zeta (state T σ θ t y)) x v' y'| ≤ N^3*a := by
    refine ((fderiv ℝ (fun y => zeta (state T σ θ t y)) x).le_opNorm₂ v' y').trans ?_
    calc
      _ ≤ (N*a)*N*N := by
        gcongr
        exact (h.dfirst_le ht).2.1
      _ = _ := by ring
  have h₂ : |zeta (state T σ θ t x) (connection (state T σ θ t x) v' y')| ≤ N^4*a^2 :=
    ((zeta (state T σ θ t x)).le_opNorm _).trans (by
      calc
        _ ≤ (N*a)*((N*a)*N*N) := by
          gcongr
          · exact h.first_le.2.2.1
          · exact ((connection (state T σ θ t x)).le_opNorm₂ v' y').trans (by
              gcongr
              exact h.first_le.1)
        _ = _ := by ring)
  refine absorb h.one_le h.nonneg ha (i := 3) (j := 4) (by norm_num) (by norm_num) (c := 1) (d := 1)
    (by norm_num) (by norm_num) ?_
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Curvature.Strategy.Provisional.ScreenJets.PointBound
