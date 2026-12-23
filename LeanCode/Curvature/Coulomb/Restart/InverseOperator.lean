import Curvature.Coulomb.Restart.Inverse

/-!
# The bounded inverse on a leaf

Proposition `st:coulomb-restart:inverse-prop`. The solution of `Δv = div F` for a one-form with
values in a finite dimensional Euclidean space, its uniqueness among all classes in `L⁶` with a
square integrable differential, the estimates `‖dv‖₂ ≤ ‖F‖₂` and
`‖∇²v‖₂ ≤ √6 ‖∇F‖₂ + (3√3/4) C_S³K² ‖F‖₂`, and the bounded linear map `F ↦ v`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field WeakGradient Test)
open Sobolev.Homogeneous (gradientClosure testGradient testGradient_ae)
open Window (EquivalentNorm)

local notation "I" => 𝓘(ℝ, X)

/-- The constant of the inverse. -/
def inverseConstant (C_S K : ℝ) : ℝ := 1 + √6 + 3 * √3 / 4 * C_S ^ 3 * K ^ 2

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The equation has a solution of class `X(V)`. -/
theorem solution_exists (F : H1 ℝ (Form V)) : ∃ v : Elliptic.X ℝ V,
    S.fluxL V (v.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ := by
  let b := stdOrthonormalBasis ℝ V
  choose w hw using fun k => S.scalar_solution (mapH (innerSL ℝ (b k)) F)
  choose u _ hu using fun k => mapX_exists (ContinuousLinearMap.toSpanSingleton ℝ (b k)) (w k)
  have hs : (∑ k, u k).gradient = ∑ k, (u k).gradient := map_sum (Elliptic.X.gradientL ℝ V) u _
  have he : (∑ k, u k).gradient - F.value = ∑ k, mapL (ContinuousLinearMap.toSpanSingleton ℝ
      (b k)) ((w k).gradient - (mapH (innerSL ℝ (b k)) F).value) := by
    rw [hs]
    simp only [hu, map_sub, Finset.sum_sub_distrib, mapH_value]
    rw [sum_components]
  refine ⟨∑ k, u k, ?_⟩
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [S.fluxL_map]
  exact mapL_orthogonal _ (hw k)

/-- A gradient whose flux is orthogonal to all gradients vanishes. -/
theorem potential_zero {x : L2Field (Form V)} (hx : x ∈ gradientClosure ℝ V)
    (h : S.fluxL V x ∈ (gradientClosure ℝ V)ᗮ) : x = 0 := by
  have h₀ : ⟪S.fluxL V x, x⟫ = 0 := (Submodule.mem_orthogonal' _ _).mp h x hx
  rw [← S.size_sq_flux] at h₀
  exact ((S.normOne V).eq_zero).mp (pow_eq_zero_iff two_ne_zero |>.mp h₀)

/-- The equation tested with the solution. -/
theorem gradient_le {x F : L2Field (Form V)} (hx : x ∈ gradientClosure ℝ V)
    (h : S.fluxL V (x - F) ∈ (gradientClosure ℝ V)ᗮ) :
    size S.riem 2 (fieldOne x) ≤ size S.riem 2 (fieldOne F) := by
  have h₀ : ⟪S.fluxL V (x - F), x⟫ = 0 := (Submodule.mem_orthogonal' _ _).mp h x hx
  have hs : ⟪S.fluxL V x, x - F⟫ = 0 := by rw [S.fluxL_symm, real_inner_comm, h₀]
  have h₁ := S.size_sq_flux F
  have h₂ := S.size_sq_flux (x - F)
  have h₃ := S.size_sq_flux x
  have hd : ⟪S.fluxL V F, F⟫ = ⟪S.fluxL V x, x⟫ - ⟪S.fluxL V x, x - F⟫ -
      ⟪S.fluxL V (x - F), x⟫ + ⟪S.fluxL V (x - F), x - F⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h₀, hs, sub_zero, sub_zero, ← h₁, ← h₂, ← h₃] at hd
  exact le_of_sq_le_sq (hd ▸ le_add_of_nonneg_right (sq_nonneg _)) ENNReal.toReal_nonneg

theorem _root_.Curvature.Coulomb.gradient_ext {u v : Elliptic.X ℝ V}
    (h : u.gradient = v.gradient) : u = v :=
  Elliptic.X.ext (congrArg (Sobolev.Homogeneous.J ℝ) (Subtype.ext h : u.base = v.base))

theorem solution_unique {F : H1 ℝ (Form V)} {u v : Elliptic.X ℝ V}
    (hu : S.fluxL V (u.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ)
    (hv : S.fluxL V (v.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ) : u = v := by
  refine gradient_ext (sub_eq_zero.mp (S.potential_zero
    (Submodule.sub_mem _ u.base.property v.base.property) ?_))
  have h := Submodule.sub_mem _ hu hv
  rwa [← map_sub, sub_sub_sub_cancel_right] at h

/-- A locally integrable divergence is determined by the one-form. -/
theorem _root_.Curvature.Coulomb.divergence_zero {g : BilinearField I X}
    (hg : IsRiemannian I g) {F : Field X V 1} {f : X → V}
    (hf : LocallyIntegrable f (volumeMeasure hg)) (h : HasDivergence hg F f)
    (h₀ : ∀ w : Tests X V, divergence hg F w = 0) : ∀ᵐ x, f x = 0 := by
  letI := FiniteDimensional.complete ℝ V
  have hs := Sobolev.test_separation (Ω := ⊤) (μ := volumeMeasure hg)
    (hf.locallyIntegrableOn _) fun φ => ?_
  · rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hs
    exact (ae_density hg).mp hs
  · rw [Sobolev.test_integral_eq]
    refine ext_inner_right ℝ fun e => ?_
    let w : Tests X V := ⟨fun x => φ x • e, (φ.contDiff.smul contDiff_const).contMDiff,
      φ.hasCompactSupport.smul_right⟩
    have hw := (h w).symm.trans (h₀ w)
    have hi : Integrable (fun x => φ x • f x) (volumeMeasure hg) :=
      Sobolev.integrable_test_smul (hf.locallyIntegrableOn _) φ
    rw [real_inner_comm, ← integral_inner hi e, inner_zero_left, ← hw]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪e, φ x • f x⟫ = ⟪f x, φ x • e⟫
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]

omit [FiniteDimensional ℝ V] in
theorem _root_.Curvature.Coulomb.fieldTwo_sub (F G : X → Form (Form V)) :
    fieldTwo (F - G) = fieldTwo F - fieldTwo G :=
  funext fun x => field_ext fun J => by
    rw [Pi.sub_apply, _root_.sub_apply, fieldTwo, fieldTwo, fieldTwo, ofEntries_axis,
      ofEntries_axis, ofEntries_axis]
    rfl

/-- The traces of the covariant derivatives of two one-forms with equal divergence agree. -/
theorem trace_eq {G F : H1 ℝ (Form V)}
    (h : S.fluxL V (G.value - F.value) ∈ (gradientClosure ℝ V)ᗮ) :
    ∀ᵐ x, traceForm S.riem (fieldTwo (S.covL V G)) x =
      traceForm S.riem (fieldTwo (S.covL V F)) x := by
  obtain ⟨hl, hd⟩ := hasDivergence_trace S.riem (S.weakCov (G - F))
  have hz := divergence_zero S.riem hl hd fun w => by
    rw [S.divergence_flux]
    exact neg_eq_zero.mpr ((mem_orthogonal_iff _).mp h (ofTests w))
  have hc : ∀ᵐ x, fieldTwo (S.covL V (G - F)) x =
      (fieldTwo (S.covL V G) - fieldTwo (S.covL V F)) x := by
    rw [map_sub]
    exact (fieldTwo_congr (Lp.coeFn_sub (S.covL V G) (S.covL V F))).mono fun x hx =>
      hx.trans (congrFun (fieldTwo_sub _ _) x)
  filter_upwards [hz, hc] with x h₁ h₂
  have h₃ := traceForm_sub S.riem (fieldTwo (S.covL V G)) (fieldTwo (S.covL V F)) x
  rw [traceForm, Sequence.Bundle.trace, ← h₂] at h₃
  exact sub_eq_zero.mp (h₃.symm.trans h₁)

/-- The Hessian bound for the solution. -/
theorem hessian_le {v : Elliptic.X ℝ V} {F : H1 ℝ (Form V)}
    (h : S.fluxL V (v.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ) :
    size S.riem 2 (fieldTwo (S.covL V (dX V v))) ≤
      √6 * size S.riem 2 (fieldTwo (S.covL V F)) +
        3 * √3 / 4 * C_S ^ 3 * K ^ 2 * size S.riem 2 (fieldOne F.value) := by
  have hb := (bochner_vector S.sobolev S.nonneg S.ricci (S.isX v)).2
  have ht := (ae_density S.riem).mpr (S.trace_eq (G := dX V v) h)
  rw [eLpNorm_congr_ae ht] at hb
  have hn := trace_norm S.riem 2 (fieldTwo (S.covL V F))
  have hf := (S.two_mem (S.covL V F)).finite
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 3)] at hr
  have hg := S.gradient_le v.base.property h
  have hc : 0 ≤ 3 * √3 / 4 * C_S ^ 3 * K ^ 2 := by
    have := S.sobolev.1
    positivity
  refine hb.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hg hc))
  refine (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg 2)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  rfl

theorem _root_.Curvature.Coulomb.solution_arith {x A y B q c : ℝ} (h₁ : x ≤ A)
    (h₂ : y ≤ q * B + c * A) (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    x + y ≤ (1 + q + c) * (A + B) := by
  nlinarith [mul_nonneg hc hB, mul_nonneg hq hA]

include S in
theorem hessian_constant : 0 ≤ 3 * √3 / 4 * C_S ^ 3 * K ^ 2 := by
  have := S.sobolev.1
  positivity

include S in
theorem inverseConstant_nonneg : 0 ≤ inverseConstant C_S K :=
  add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg 6)) S.hessian_constant

/-- The intrinsic norm of a solution. -/
theorem solution_size {v : Elliptic.X ℝ V} {F : H1 ℝ (Form V)}
    (h : S.fluxL V (v.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ) :
    (S.normX V).size v ≤ inverseConstant C_S K * (S.normH V).size F := by
  rw [S.normX_size, S.normH_size]
  exact solution_arith (S.gradient_le v.base.property h) (S.hessian_le h) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (Real.sqrt_nonneg 6) S.hessian_constant

theorem _root_.Curvature.Coulomb.value_add_H {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (F G : H1 ℝ W) :
    (F + G).value = F.value + G.value := rfl

theorem _root_.Curvature.Coulomb.value_smul_H {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (c : ℝ) (F : H1 ℝ W) :
    (c • F).value = c • F.value := rfl

theorem _root_.Curvature.Coulomb.gradient_add_X (u v : Elliptic.X ℝ V) :
    (u + v).gradient = u.gradient + v.gradient := map_add (Elliptic.X.gradientL ℝ V) u v

theorem _root_.Curvature.Coulomb.gradient_smul_X (c : ℝ) (u : Elliptic.X ℝ V) :
    (c • u).gradient = c • u.gradient := map_smul (Elliptic.X.gradientL ℝ V) c u

variable (V) in
/-- The solutions depend linearly and continuously on the data. -/
theorem inverse_exists : ∃ R : H1 ℝ (Form V) →L[ℝ] Elliptic.X ℝ V, ∀ F : H1 ℝ (Form V),
    S.fluxL V ((R F).gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ := by
  choose r hr using S.solution_exists (V := V)
  have hadd (F G : H1 ℝ (Form V)) : r (F + G) = r F + r G := by
    refine S.solution_unique (hr (F + G)) ?_
    have h := Submodule.add_mem _ (hr F) (hr G)
    rw [← map_add, sub_add_sub_comm] at h
    rw [gradient_add_X, value_add_H]
    exact h
  have hsmul (c : ℝ) (F : H1 ℝ (Form V)) : r (c • F) = c • r F := by
    refine S.solution_unique (hr (c • F)) ?_
    have h := Submodule.smul_mem _ c (hr F)
    rw [← map_smul, smul_sub] at h
    rw [gradient_smul_X, value_smul_H]
    exact h
  have hb (F : H1 ℝ (Form V)) :
      ‖r F‖ ≤ (S.normX V).const * (inverseConstant C_S K * (S.normH V).const) * ‖F‖ := by
    have h₁ := (S.normX V).lower (r F)
    have h₂ := (S.normH V).upper F
    rw [mul_assoc, mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left ((S.solution_size (hr F)).trans
      (mul_le_mul_of_nonneg_left h₂ S.inverseConstant_nonneg)) (S.normX V).const_pos.le)
  let L : H1 ℝ (Form V) →ₗ[ℝ] Elliptic.X ℝ V := ⟨⟨r, hadd⟩, hsmul⟩
  exact ⟨L.mkContinuous _ hb, hr⟩

variable (V) in
/-- The bounded inverse `R_g`. -/
def inverse : H1 ℝ (Form V) →L[ℝ] Elliptic.X ℝ V := (S.inverse_exists V).choose

theorem inverse_spec (F : H1 ℝ (Form V)) :
    S.fluxL V ((S.inverse V F).gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ :=
  (S.inverse_exists V).choose_spec F

theorem inverse_unique {F : H1 ℝ (Form V)} {v : Elliptic.X ℝ V}
    (h : S.fluxL V (v.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ) : v = S.inverse V F :=
  S.solution_unique h (S.inverse_spec F)

theorem inverse_size (F : H1 ℝ (Form V)) :
    (S.normX V).size (S.inverse V F) ≤ inverseConstant C_S K * (S.normH V).size F :=
  S.solution_size (S.inverse_spec F)

/-- The inverse is bounded by `C_R` for the intrinsic norms. -/
theorem inverse_conj : ‖(S.normH V).conj (S.normX V) (S.inverse V)‖ ≤ inverseConstant C_S K :=
  (S.normH V).conj_norm_le (S.normX V) S.inverseConstant_nonneg S.inverse_size

/-- The components of a square integrable one-form. -/
theorem _root_.Curvature.Coulomb.CoordinateLeaf.exists_components (S : CoordinateLeaf)
    {U : Field X V 1} (hU : Mem S.riem 2 U) :
    ∃ F : L2Field (Form V), ∀ᵐ x, U x = fieldOne F x := by
  have h := memLp_piLp_iff.mp (S.array_of_mem one_le_two hU)
  have hf : MemLp (fun x => (WithLp.toLp 2 fun j => slotArray U x fun _ => j : Form V)) 2 :=
    memLp_piLp_iff.mpr fun j => h fun _ => j
  refine ⟨hf.toLp _, ?_⟩
  filter_upwards [hf.coeFn_toLp] with x hx
  refine field_ext fun J => ?_
  rw [fieldOne_axis, hx]
  refine congrArg (U x) (funext fun k => ?_)
  rw [Fin.fin_one_eq_zero k]
  rfl

omit [FiniteDimensional ℝ V] in
theorem _root_.Curvature.Coulomb.divergence_congr {g : BilinearField I X}
    (hg : IsRiemannian I g) {F G : Field X V 1} (h : ∀ᵐ x, F x = G x) (w : Tests X V) :
    divergence hg F w = divergence hg G w := by
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [(ae_density hg).mpr h] with x hx
  rw [pair, pair, Sequence.Bundle.pair, Sequence.Bundle.pair, hx]

/-- A class in `L⁶` is determined by its square integrable weak gradient. -/
theorem _root_.Curvature.Coulomb.potential_class {v : X → V} {G : L2Field (Form V)}
    (hm : MemLp v 6 volume) (hg : WeakGradient ⊤ v G) : G ∈ gradientClosure ℝ V ∧
      ∀ u : Elliptic.X ℝ V, u.gradient = G → v =ᵐ[volume] u.value := by
  letI := FiniteDimensional.complete ℝ V
  have hw : WeakGradient ⊤ (hm.toLp v) G := WeakGradient.congr_top hg hm.coeFn_toLp.symm .rfl
  obtain ⟨x, hx, hx'⟩ := Sobolev.Homogeneous.exists_preimage ℝ (hm.toLp v) G hw
  refine ⟨hx' ▸ x.property, fun u hu => ?_⟩
  have hb : u.base = x := Subtype.ext (hu.trans hx'.symm)
  have he : u.value = hm.toLp v := (congrArg (Sobolev.Homogeneous.J ℝ) hb).trans hx
  rw [he]
  exact hm.coeFn_toLp.symm

/-- Uniqueness among all classes in `L⁶` with a square integrable differential. -/
theorem solution_class {F : H1 ℝ (Form V)} {v : X → V} {w : Field X V 1}
    (hv : MemLp v 6 (volumeMeasure S.riem)) (hw : Mem S.riem 2 w)
    (h : WeakCov S.g (function v) w)
    (he : ∀ φ : Tests X V, divergence S.riem w φ = divergence S.riem (fieldOne F.value) φ)
    {u : Elliptic.X ℝ V} (hu : S.fluxL V (u.gradient - F.value) ∈ (gradientClosure ℝ V)ᗮ) :
    v =ᵐ[volume] u.value := by
  obtain ⟨G, hG⟩ := S.exists_components hw
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨hm, hg⟩ := S.exists_potential hv hG h
  obtain ⟨hc, hp⟩ := potential_class hm hg
  have hd := (S.divergence_iff G F.value).mp fun φ => by
    rw [← he φ, divergence_congr S.riem hG φ]
  refine hp u (sub_eq_zero.mp (S.potential_zero (Submodule.sub_mem _ u.base.property hc) ?_))
  have hh := Submodule.sub_mem _ hu hd
  rwa [← map_sub, sub_sub_sub_cancel_right] at hh

/-- Proposition `st:coulomb-restart:inverse-prop` for a leaf in global coordinates. For every
`F` in `H¹_ext(g;V)` there is exactly one class `v` in `L⁶` with square integrable differential
and `Δv = div F` in distributions. It belongs to `X_g(V)`, with the stated estimates. -/
theorem inverse_prop {F : Field X V 1} {G : Field X V 2} (h : IsH1 S.riem F G) :
    ∃ (v : X → V) (w : Field X V 1) (H : Field X V 2), IsX S.riem v w H ∧
      (∀ φ : Tests X V, divergence S.riem w φ = divergence S.riem F φ) ∧
      size S.riem 2 w ≤ size S.riem 2 F ∧
      size S.riem 2 H ≤ √6 * size S.riem 2 G +
        3 * √3 / 4 * C_S ^ 3 * K ^ 2 * size S.riem 2 F ∧
      Coulomb.normX S.riem w H ≤ inverseConstant C_S K * normH1 S.riem F G ∧
      ∀ (v' : X → V) (w' : Field X V 1), MemLp v' 6 (volumeMeasure S.riem) → Mem S.riem 2 w' →
        WeakCov S.g (function v') w' →
        (∀ φ : Tests X V, divergence S.riem w' φ = divergence S.riem F φ) →
          v' =ᵐ[volumeMeasure S.riem] v := by
  obtain ⟨u, h₁, h₂⟩ := S.exists_form h
  obtain ⟨z, hz⟩ := S.solution_exists u
  have e₁ := S.size_congr 2 h₁
  have e₂ := S.size_congr 2 h₂
  have e₃ := S.normH_eq h₁ h₂
  have hd := (S.divergence_iff z.gradient u.value).mpr hz
  refine ⟨z.value, fieldOne z.gradient, fieldTwo (S.covL V (dX V z)), S.isX z, fun φ => ?_, ?_,
    ?_, ?_, fun v' w' hv hw hc he => ?_⟩
  · rw [divergence_congr S.riem h₁ φ]
    exact hd φ
  · rw [e₁]
    exact S.gradient_le z.base.property hz
  · rw [e₁, e₂]
    exact S.hessian_le hz
  · rw [e₃]
    exact S.solution_size hz
  · have hc' (φ : Tests X V) : divergence S.riem w' φ = divergence S.riem (fieldOne u.value) φ := by
      rw [he φ, divergence_congr S.riem h₁ φ]
    exact (ae_density S.riem).mpr (S.solution_class hv hw hc hc' hz)

end RegularLeaf

/-- Proposition `st:coulomb-restart:inverse-prop` for the leaves of a window, possibly a
singleton. -/
theorem WindowData.inverse_prop {a b C_S K C_A : ℝ} (D : WindowData a b C_S K C_A) {t : ℝ}
    (ht : t ∈ Icc a b) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    (∀ (F : Field X V 1) (G : Field X V 2), IsH1 (D.riemannian ht) F G →
      ∃ (v : X → V) (w : Field X V 1) (H : Field X V 2), IsX (D.riemannian ht) v w H ∧
        (∀ φ : Tests X V, divergence (D.riemannian ht) w φ = divergence (D.riemannian ht) F φ) ∧
        size (D.riemannian ht) 2 w ≤ size (D.riemannian ht) 2 F ∧
        size (D.riemannian ht) 2 H ≤ √6 * size (D.riemannian ht) 2 G +
          3 * √3 / 4 * C_S ^ 3 * K ^ 2 * size (D.riemannian ht) 2 F ∧
        normX (D.riemannian ht) w H ≤ inverseConstant C_S K * normH1 (D.riemannian ht) F G ∧
        ∀ (v' : X → V) (w' : Field X V 1), MemLp v' 6 (volumeMeasure (D.riemannian ht)) →
          Mem (D.riemannian ht) 2 w' → WeakCov (D.metric t) (function v') w' →
          (∀ φ : Tests X V, divergence (D.riemannian ht) w' φ =
            divergence (D.riemannian ht) F φ) → v' =ᵐ[volumeMeasure (D.riemannian ht)] v) ∧
    ∃ R : ((D.leaf ht).normH V).Space →L[ℝ] ((D.leaf ht).normX V).Space,
      ‖R‖ ≤ inverseConstant C_S K ∧ ∀ (F : H1 ℝ (Form V)) (φ : Tests X V),
        divergence (D.riemannian ht)
          (fieldOne (((D.leaf ht).normX V).equiv
            (R (((D.leaf ht).normH V).equiv.symm F))).gradient) φ =
        divergence (D.riemannian ht) (fieldOne F.value) φ := by
  refine ⟨fun F G h => (D.regularLeaf ht).inverse_prop h, ?_⟩
  refine ⟨((D.regularLeaf ht).normH V).conj ((D.regularLeaf ht).normX V)
    ((D.regularLeaf ht).inverse V), (D.regularLeaf ht).inverse_conj, fun F φ => ?_⟩
  exact ((D.regularLeaf ht).divergence_iff _ _).mpr ((D.regularLeaf ht).inverse_spec F) φ

end Curvature.Coulomb
