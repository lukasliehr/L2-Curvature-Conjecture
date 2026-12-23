import Curvature.Atoms.Setting.Tests
import Curvature.Atoms.Setting.Arrays
import Curvature.Connection.KEvolution.Hessian
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Lengths of differentiated scalars and of the connection coefficients

For `st:fd156-1:cut` and `st:fd156-1:norms`. All lengths are square sums of frame components. The
slice Hessian has the frame components of the Levi-Civita Hessian of the slice, by
`Connection.Setting.spatialHessian_eq`. A complex scalar is measured by the Hermitian
complexification of the real length, `|U|² = |Re U|² + |Im U|²`, and is a test exactly when its real
and imaginary parts are tests.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab

open Atoms (arraySq connection spatialConnectionSq spatialMatrixDerivativeSq Test
  differentialSupport)
open Connection (D Mat matrix upperSquares lower)

section Array

variable {ι : Type*} [Fintype ι]

theorem arraySq_nonneg (u : ι → ℝ) : 0 ≤ arraySq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem upperSquares_nonneg (B : Mat) : 0 ≤ upperSquares B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- An entry is at most the length of the array. -/
theorem abs_le_length (u : ι → ℝ) (i : ι) : |u i| ≤ √(arraySq u) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

/-- The length of an array is at most the sum of the lengths of its entries. -/
theorem length_le_sum (u : ι → ℝ) : √(arraySq u) ≤ ∑ i, |u i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  refine (Finset.sum_congr rfl fun i _ => (sq_abs (u i)).symm).trans_le ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

end Array

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Definitions

variable (C : Connection.Setting I g t) (f : M → ℝ) (p : M)

/-- The length `|df|` of the spatial frame derivatives. -/
def gradLen : ℝ := √(arraySq (C.d f p))

/-- The length `|Tf|`. -/
def timeLen : ℝ := |C.T f p|

/-- The length `|d²f|` of the array `(e_i(e_j f))`. -/
def secondLen : ℝ := √(∑ j, arraySq (C.d (fun q => C.d f q j) p))

/-- The length `|T(df)|` of the array `(T(e_i f))`. -/
def mixedLen : ℝ := √(∑ i, C.T (fun q => C.d f q i) p ^ 2)

/-- The metric length `|∇²f|` of the slice Hessian. -/
def hessLen : ℝ := √(∑ i, ∑ j, C.spatialHessian f i j p ^ 2)

/-- The length `|A|` of the spatial connection matrices, with independent lowered entries. -/
def spatialLen : ℝ := √(spatialConnectionSq C p)

/-- The length `|dA|`. -/
def spatialGradLen : ℝ := √(∑ j : Fin 3, spatialMatrixDerivativeSq C (connection C j.succ) p)

/-- The length `|A₀|`. -/
def temporalLen : ℝ := √(upperSquares (connection C 0 p))

/-- The length `|dA₀|`. -/
def temporalGradLen : ℝ := √(spatialMatrixDerivativeSq C (connection C 0) p)

/-- The length `|TA₀|`. -/
def temporalTimeLen : ℝ := √(upperSquares (matrix (D I (C.e 0)) (connection C 0) p))

/-- The length `|a|` of `a = d log n`. -/
def lapseLen : ℝ := √(C.normSqA p)

theorem gradLen_nonneg : 0 ≤ gradLen C f p := Real.sqrt_nonneg _

theorem timeLen_nonneg : 0 ≤ timeLen C f p := abs_nonneg _

theorem secondLen_nonneg : 0 ≤ secondLen C f p := Real.sqrt_nonneg _

theorem mixedLen_nonneg : 0 ≤ mixedLen C f p := Real.sqrt_nonneg _

theorem hessLen_nonneg : 0 ≤ hessLen C f p := Real.sqrt_nonneg _

end Definitions

section Regular

variable (C : Connection.Setting I g t) {f : M → ℝ}

omit [FiniteDimensional ℝ E] in
theorem scalar_continuous (hf : SmoothScalar I f) : Continuous f := hf.mdifferentiable.continuous

theorem smooth_d (hf : SmoothScalar I f) (i : Fin 3) : SmoothScalar I fun q => C.d f q i :=
  hf.directional (C.smooth i.succ)

theorem smooth_T (hf : SmoothScalar I f) : SmoothScalar I (C.T f) := hf.directional (C.smooth 0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smooth_square {u : M → ℝ} (hu : SmoothScalar I u) : SmoothScalar I fun p => u p ^ 2 := by
  simpa only [sq] using hu.mul hu

theorem smooth_spatialHessian (hf : SmoothScalar I f) (i j : Fin 3) :
    SmoothScalar I (C.spatialHessian f i j) :=
  (smooth_d C (smooth_d C hf j) i).sub (SmoothScalar.sum _ fun l =>
    (C.smooth_A i.succ l.succ j.succ).mul (smooth_d C hf l))

theorem gradLen_continuous (hf : SmoothScalar I f) : Continuous (gradLen C f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (scalar_continuous (smooth_d C hf i)).pow 2)

theorem timeLen_continuous (hf : SmoothScalar I f) : Continuous (timeLen C f) :=
  (scalar_continuous (smooth_T C hf)).abs

theorem secondLen_continuous (hf : SmoothScalar I f) : Continuous (secondLen C f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    (scalar_continuous (smooth_d C (smooth_d C hf j) i)).pow 2)

theorem mixedLen_continuous (hf : SmoothScalar I f) : Continuous (mixedLen C f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (scalar_continuous (smooth_T C (smooth_d C hf i))).pow 2)

theorem hessLen_continuous (hf : SmoothScalar I f) : Continuous (hessLen C f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (scalar_continuous (smooth_spatialHessian C hf i j)).pow 2)

theorem smooth_connection (μ α γ : Fin 4) : SmoothScalar I fun p => connection C μ p α γ := by
  have h (p : M) : connection C μ p α γ = Connection.sign α * C.A μ p α γ := rfl
  simp only [h]
  exact (SmoothScalar.constant _).mul (C.smooth_A μ α γ)

theorem upperSquares_continuous {u : M → Mat} (hu : ∀ α γ, Continuous fun p => u p α γ) :
    Continuous fun p => upperSquares (u p) :=
  continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun γ _ => by
    split_ifs
    · exact (hu α γ).pow 2
    · exact continuous_const

theorem spatialLen_continuous : Continuous (spatialLen C) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => upperSquares_continuous
    fun α γ => scalar_continuous (smooth_connection C i.succ α γ))

theorem temporalLen_continuous : Continuous (temporalLen C) :=
  Real.continuous_sqrt.comp (upperSquares_continuous fun α γ =>
    scalar_continuous (smooth_connection C 0 α γ))

theorem spatialGradLen_continuous : Continuous (spatialGradLen C) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    upperSquares_continuous fun α γ =>
      scalar_continuous ((smooth_connection C j.succ α γ).directional (C.smooth i.succ)))

theorem temporalGradLen_continuous : Continuous (temporalGradLen C) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => upperSquares_continuous
    fun α γ => scalar_continuous ((smooth_connection C 0 α γ).directional (C.smooth i.succ)))

theorem temporalTimeLen_continuous : Continuous (temporalTimeLen C) :=
  Real.continuous_sqrt.comp (upperSquares_continuous fun α γ =>
    scalar_continuous ((smooth_connection C 0 α γ).directional (C.smooth 0)))

theorem lapseLen_continuous : Continuous (lapseLen C) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (scalar_continuous (C.smooth_a i)).pow 2)

end Regular

section Support

variable (C : Connection.Setting I g t) {f : M → ℝ} {p : M}

theorem d_eq_zero (hp : p ∉ differentialSupport I f) : C.d f p = 0 := by
  funext i
  rw [Connection.Setting.d,D,Atoms.derivative_zero hp,zero_apply]
  rfl

theorem T_eq_zero (hp : p ∉ differentialSupport I f) : C.T f p = 0 := by
  rw [Connection.Setting.T,D,Atoms.derivative_zero hp,zero_apply]

theorem dd_eq_zero (hp : p ∉ differentialSupport I f) (j : Fin 3) :
    C.d (fun q => C.d f q j) p = 0 := by
  funext i
  exact congrArg (fun L => L (C.e i.succ p)) (Atoms.frame_derivative_zero C hp j.succ)

theorem Td_eq_zero (hp : p ∉ differentialSupport I f) (j : Fin 3) :
    C.T (fun q => C.d f q j) p = 0 :=
  congrArg (fun L => L (C.e 0 p)) (Atoms.frame_derivative_zero C hp j.succ)

theorem dT_eq_zero (hp : p ∉ differentialSupport I f) : C.d (C.T f) p = 0 := by
  funext i
  exact congrArg (fun L => L (C.e i.succ p)) (Atoms.frame_derivative_zero C hp 0)

theorem gradLen_zero (hp : p ∉ differentialSupport I f) : gradLen C f p = 0 := by
  simp [gradLen,d_eq_zero C hp,arraySq]

theorem timeLen_zero (hp : p ∉ differentialSupport I f) : timeLen C f p = 0 := by
  simp [timeLen,T_eq_zero C hp]

theorem secondLen_zero (hp : p ∉ differentialSupport I f) : secondLen C f p = 0 := by
  simp [secondLen,dd_eq_zero C hp,arraySq]

theorem mixedLen_zero (hp : p ∉ differentialSupport I f) : mixedLen C f p = 0 := by
  simp [mixedLen,Td_eq_zero C hp]

theorem gradLen_T_zero (hp : p ∉ differentialSupport I f) : gradLen C (C.T f) p = 0 := by
  simp [gradLen,dT_eq_zero C hp,arraySq]

theorem hessLen_zero (hp : p ∉ differentialSupport I f) : hessLen C f p = 0 := by
  simp [hessLen,Connection.Setting.spatialHessian,dd_eq_zero C hp,d_eq_zero C hp]

end Support

section Complex

variable {𝕜 : Type*} [RCLike 𝕜]

omit [TopologicalSpace M] in
/-- The Hermitian complexification `|U|² = |Re U|² + |Im U|²` of a real length. -/
def herm (a : (M → ℝ) → M → ℝ) (φ : M → 𝕜) (p : M) : ℝ :=
  √(a (fun q => RCLike.re (φ q)) p ^ 2 + a (fun q => RCLike.im (φ q)) p ^ 2)

omit [TopologicalSpace M] in
theorem herm_sq (a : (M → ℝ) → M → ℝ) (φ : M → 𝕜) (p : M) : herm a φ p ^ 2 =
    a (fun q => RCLike.re (φ q)) p ^ 2 + a (fun q => RCLike.im (φ q)) p ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [TopologicalSpace M] in
/-- On real scalars the complexified length is the real one. -/
theorem herm_real {a : (M → ℝ) → M → ℝ} (h₀ : ∀ p, a (fun _ => 0) p = 0)
    (hp : ∀ f p, 0 ≤ a f p) (φ : M → ℝ) : herm a φ = a φ := by
  funext p
  simp only [herm,RCLike.re_to_real,RCLike.im_to_real,h₀,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero]
  exact Real.sqrt_sq (hp φ p)

variable (I) in
/-- Real or complex scalars, smooth up to the caps, whose full differential has compact support. -/
def Tests (φ : M → 𝕜) : Prop :=
  Test I (fun q => RCLike.re (φ q)) ∧ Test I (fun q => RCLike.im (φ q))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem test_const (c : ℝ) : Test I (fun _ : M => c) := by
  refine ⟨.constant c,?_⟩
  have h : {p : M | mvfderiv I (fun _ : M => c) p ≠ 0} = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => hp ?_
    rw [mvfderiv_const]
  rw [differentialSupport,h,closure_empty]
  exact isCompact_empty

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem tests_real (φ : M → ℝ) : Tests I φ ↔ Test I φ :=
  ⟨fun h => h.1,fun h => ⟨h,test_const 0⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Continuous linear maps commute with the derivative. -/
theorem deriv_clm {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (L : F →L[ℝ] F') {u : M → F} {p : M}
    (hu : MDifferentiableAt I 𝓘(ℝ,F) u p) (v : TangentSpace I p) :
    mvfderiv I (fun q => L (u q)) p v = L (mvfderiv I u p v) := by
  have h := mfderiv_comp_apply p L.mdifferentiableAt hu v
  rw [L.mfderiv_eq] at h
  exact h

section Parts

variable {φ : M → 𝕜} (h₁ : SmoothScalar I fun q => RCLike.re (φ q))
    (h₂ : SmoothScalar I fun q => RCLike.im (φ q))
include h₁ h₂

omit [FiniteDimensional ℝ E] in
theorem parts_differentiable : MDifferentiable I 𝓘(ℝ,𝕜) φ := by
  have h (u : M → ℝ) (hu : SmoothScalar I u) (c : 𝕜) :
      MDifferentiable I 𝓘(ℝ,𝕜) fun q => (u q) • c := fun q =>
    (((ContinuousLinearMap.id ℝ ℝ).smulRight c).mdifferentiableAt).comp q (hu.mdifferentiable q)
  have he : φ = (fun q => (RCLike.re (φ q)) • (1 : 𝕜)) + fun q => (RCLike.im (φ q)) • RCLike.I := by
    funext q
    rw [Pi.add_apply,RCLike.real_smul_eq_coe_mul,RCLike.real_smul_eq_coe_mul,mul_one]
    exact (RCLike.re_add_im (φ q)).symm
  rw [he]
  exact (h _ h₁ 1).add (h _ h₂ RCLike.I)

omit [FiniteDimensional ℝ E] in
/-- The real and imaginary parts of the differential of a complex scalar. -/
theorem parts_deriv (p : M) (v : TangentSpace I p) :
    RCLike.re (mvfderiv I φ p v) = mvfderiv I (fun q => RCLike.re (φ q)) p v ∧
      RCLike.im (mvfderiv I φ p v) = mvfderiv I (fun q => RCLike.im (φ q)) p v :=
  ⟨(deriv_clm RCLike.reCLM (parts_differentiable h₁ h₂ p) v).symm,
    (deriv_clm RCLike.imCLM (parts_differentiable h₁ h₂ p) v).symm⟩

/-- The complexified length of the spatial derivatives is the Hermitian length of the array of the
complex frame derivatives. -/
theorem herm_gradLen (C : Connection.Setting I g t) (p : M) : herm (gradLen C) φ p =
    √(∑ i : Fin 3, ‖mvfderiv I φ p (C.e i.succ p)‖ ^ 2) := by
  refine congrArg Real.sqrt ?_
  rw [gradLen,gradLen,Real.sq_sqrt (arraySq_nonneg _),Real.sq_sqrt (arraySq_nonneg _),arraySq,
    arraySq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hr,hi⟩ := parts_deriv h₁ h₂ p (C.e i.succ p)
  rw [RCLike.norm_sq_eq_def,hr,hi,sq,sq]
  rfl

theorem herm_timeLen (C : Connection.Setting I g t) (p : M) :
    herm (timeLen C) φ p = ‖mvfderiv I φ p (C.e 0 p)‖ := by
  obtain ⟨hr,hi⟩ := parts_deriv h₁ h₂ p (C.e 0 p)
  rw [← Real.sqrt_sq (norm_nonneg _),RCLike.norm_sq_eq_def,hr,hi]
  refine congrArg Real.sqrt ?_
  rw [timeLen,timeLen,sq_abs,sq_abs,sq,sq]
  rfl

omit [FiniteDimensional ℝ E] in
theorem parts_support : closure {p | mvfderiv I φ p ≠ 0} =
    differentialSupport I (fun q => RCLike.re (φ q)) ∪
      differentialSupport I (fun q => RCLike.im (φ q)) := by
  rw [differentialSupport,differentialSupport,← closure_union]
  refine congrArg closure (Set.ext fun p => ?_)
  rw [mem_union,mem_setOf_eq,mem_setOf_eq,mem_setOf_eq,← not_and_or,not_iff_not]
  constructor
  · intro h
    constructor <;> refine ContinuousLinearMap.ext fun v => ?_
    · rw [← (parts_deriv h₁ h₂ p v).1,h,zero_apply,map_zero,zero_apply]
    · rw [← (parts_deriv h₁ h₂ p v).2,h,zero_apply,map_zero,zero_apply]
  · rintro ⟨hr,hi⟩
    refine ContinuousLinearMap.ext fun v => RCLike.ext ?_ ?_
    · rw [(parts_deriv h₁ h₂ p v).1,hr,zero_apply,zero_apply,map_zero]
    · rw [(parts_deriv h₁ h₂ p v).2,hi,zero_apply,zero_apply,map_zero]

end Parts

omit [FiniteDimensional ℝ E] in
/-- The test class in terms of the full complex differential. -/
theorem tests_iff (φ : M → 𝕜) : Tests I φ ↔
    (SmoothScalar I (fun q => RCLike.re (φ q)) ∧ SmoothScalar I fun q => RCLike.im (φ q)) ∧
      IsCompact (closure {p | mvfderiv I φ p ≠ 0}) := by
  constructor
  · intro h
    refine ⟨⟨h.1.smooth,h.2.smooth⟩,?_⟩
    rw [parts_support h.1.smooth h.2.smooth]
    exact h.1.compact.union h.2.compact
  · rintro ⟨⟨h₁,h₂⟩,hc⟩
    rw [parts_support h₁ h₂] at hc
    exact ⟨⟨h₁,hc.of_isClosed_subset isClosed_closure subset_union_left⟩,
      ⟨h₂,hc.of_isClosed_subset isClosed_closure subset_union_right⟩⟩

end Complex
end Curvature.ProductSlab
