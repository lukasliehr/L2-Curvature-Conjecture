import Curvature.Elliptic.Flat.Column
import Curvature.Sobolev.Homogeneous.Core
import Mathlib.MeasureTheory.Function.Holder

/-!
# The Euclidean scalar and divergence source operators

Lemma `st:fd172-1:flat-source`. Both operators are the continuous extensions of the
classical formulas on compact smooth inputs. The weak identities are closed conditions
in the Lebesgue classes, so they pass to the extensions by density.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)
open Sobolev.Homogeneous (Test)

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]

/-- Classes of compact smooth functions. -/
def testLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Test E →ₗ[ℝ] Lp E (ENNReal.ofReal p) (volume : Measure X) where
  toFun φ := (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem testLp_ae (φ : Test E) : ⇑(testLp E p φ) =ᵐ[volume] φ :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp

theorem testLp_norm (φ : Test E) : ‖testLp E p φ‖ₑ = eLpNorm φ (ENNReal.ofReal p) volume :=
  Lp.enorm_toLp (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

theorem testLp_dense : DenseRange (testLp E p) := by
  intro f
  refine Metric.mem_closure_range_iff.mpr fun ε hε => ?_
  obtain ⟨φ,hφ⟩ := Sobolev.exists_test_approximation (Fact.out : 1 ≤ ENNReal.ofReal p)
    ENNReal.ofReal_lt_top (Lp.memLp f) hε
  refine ⟨φ,?_⟩
  rw [dist_comm,Lp.dist_def,eLpNorm_congr_ae ((testLp_ae φ).sub .rfl)]
  exact (ENNReal.toReal_lt_of_lt_ofReal hφ)

/-- Pairings with a continuous field of compact support are continuous in the class. -/
theorem pairing_continuous {W : X → E} (hW : Continuous W) (hk : HasCompactSupport W) :
    Continuous fun Z : Lp E (ENNReal.ofReal p) (volume : Measure X) => ∫ x, ⟪Z x,W x⟫ := by
  obtain ⟨q,hq,hq'⟩ : ∃ q : ℝ≥0∞, ENNReal.HolderConjugate (ENNReal.ofReal p) q ∧ 1 ≤ q :=
    ⟨_,ENNReal.HolderConjugate.conjExponent Fact.out,le_self_add⟩
  haveI := hq
  haveI : Fact (1 ≤ q) := ⟨hq'⟩
  have hm : MemLp W q volume := hW.memLp_of_hasCompactSupport hk
  let L := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (volume : Measure X) (ENNReal.ofReal p) q
  have he (Z : Lp E (ENNReal.ofReal p) (volume : Measure X)) :
      L Z (hm.toLp W) = ∫ x, ⟪Z x,W x⟫ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    rfl
  exact (L.continuous.clm_apply continuous_const).congr he

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (A : Test E →ₗ[ℝ] Lp F (ENNReal.ofReal q) (volume : Measure X))

/-- The continuous extension from compact smooth inputs. -/
def extend (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp E (ENNReal.ofReal p) (volume : Measure X) →L[ℝ] Lp F (ENNReal.ofReal q) (volume : Measure X) :=
  A.extendOfNorm (testLp E p)

variable {A} {c : ℝ} (hA : ∀ φ, ‖A φ‖ ≤ c * ‖testLp E p φ‖)
include hA

theorem extend_test (φ : Test E) : extend A p (testLp E p φ) = A φ :=
  LinearMap.extendOfNorm_eq (f := A) (e := testLp E p) testLp_dense ⟨c,hA⟩ φ

theorem extend_bound (f : Lp E (ENNReal.ofReal p) (volume : Measure X)) :
    ‖extend A p f‖ ≤ c * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := A) (e := testLp E p) testLp_dense c hA f

theorem extend_unique (U : Lp E (ENNReal.ofReal p) (volume : Measure X) →L[ℝ]
    Lp F (ENNReal.ofReal q) (volume : Measure X)) (h : ∀ φ, U (testLp E p φ) = A φ) :
    U = extend A p :=
  (LinearMap.extendOfNorm_unique (f := A) (e := testLp E p) testLp_dense c hA U
    (LinearMap.ext h)).symm

end Density

section Closed

variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

theorem entry_continuous (c : Fin 3) {g : X → ℝ} (hg : Continuous g) (hk : HasCompactSupport g) :
    Continuous fun Z : Lp X (ENNReal.ofReal p) (volume : Measure X) => ∫ x, Z x c * g x := by
  have h := pairing_continuous (p := p) (W := fun x => g x • (axis c : X)) (hg.smul continuous_const)
    hk.smul_right
  refine h.congr fun Z => integral_congr_ae (.of_forall fun x => ?_)
  change ⟪Z x,g x • (axis c : X)⟫ = _
  rw [inner_smul_right,mul_comm]
  congr 1
  exact (EuclideanSpace.inner_single_right c (1:ℝ) (Z x)).trans (by simp)

theorem gradient_continuous {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Continuous fun Z : Lp X (ENNReal.ofReal p) (volume : Measure X) =>
      ∫ x, ∑ a, Z x a * D a φ x := by
  have hc : HasCompactSupport (grad φ) := by
    have h := hk.fderiv ℝ
    refine h.mono' ?_
    refine (Function.support_subset_iff'.mpr fun x hx => ?_).trans subset_closure
    ext i
    change fderiv ℝ φ x _ = 0
    rw [Function.notMem_support.mp hx]
    rfl
  refine (pairing_continuous (p := p) (grad_smooth hφ).continuous hc).congr fun Z =>
    integral_congr_ae (.of_forall fun x => ?_)
  change ⟪Z x,grad φ x⟫ = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem scalar_continuous {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Continuous fun h : Lp ℝ (ENNReal.ofReal q) (volume : Measure X) => ∫ x, h x * φ x := by
  refine (pairing_continuous (p := q) hφ.continuous hk).congr fun h =>
    integral_congr_ae (.of_forall fun x => ?_)
  exact mul_comm _ _

end Closed

theorem potential_add {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hfk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgk : HasCompactSupport g) :
    potential (fun x => f x + g x) = fun x => potential f x + potential g x := by
  funext x
  simp only [potential,convolve,smul_add]
  exact integral_add (potential_directional hf hfk [] x).1 (potential_directional hg hgk [] x).1

theorem potential_smul (c : ℝ) (f : X → ℝ) :
    potential (fun x => c • f x) = fun x => c • potential f x := by
  funext x
  simp only [potential,convolve]
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun y => smul_comm _ _ _)

theorem grad_add {u v : X → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    grad (fun x => u x + v x) = fun x => grad u x + grad v x := by
  funext x
  ext i
  exact congrFun (D_add hu hv i) x

theorem D_const_smul (c : ℝ) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    D i (fun x => c • u x) = fun x => c • D i u x := by
  funext x
  exact DFunLike.congr_fun (((hu.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv) (axis i)

theorem grad_smul (c : ℝ) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) :
    grad (fun x => c • u x) = fun x => c • grad u x := by
  funext x
  ext i
  exact congrFun (D_const_smul c hu i) x

section Scalar

variable {p : ℝ} (hp : 3/2 < p)
include hp

theorem scalar_mem (h : Test ℝ) : MemLp (grad (potential h)) (ENNReal.ofReal p) volume :=
  ⟨(grad_smooth (potential_smooth h.contDiff h.hasCompactSupport)).continuous.aestronglyMeasurable,
    (scalar_bound hp h.contDiff h.hasCompactSupport).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport).2)⟩

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (source p))]

/-- The scalar source on tests. -/
def scalarMap : Test ℝ →ₗ[ℝ] Lp X (ENNReal.ofReal p) (volume : Measure X) where
  toFun h := (scalar_mem hp h).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_eq ?_)
    change grad (potential fun x => f x + g x) = _
    rw [potential_add f.contDiff f.hasCompactSupport g.contDiff g.hasCompactSupport,
      grad_add (potential_smooth f.contDiff f.hasCompactSupport)
        (potential_smooth g.contDiff g.hasCompactSupport)]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_eq ?_)
    change grad (potential fun x => c • f x) = _
    rw [potential_smul,grad_smul c (potential_smooth f.contDiff f.hasCompactSupport)]
    rfl

omit [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (source p))] in
theorem scalarMap_ae (h : Test ℝ) : ⇑(scalarMap hp h) =ᵐ[volume] grad (potential h) :=
  (scalar_mem hp h).coeFn_toLp

theorem scalarMap_bound (h : Test ℝ) :
    ‖scalarMap hp h‖ ≤ max (scalarCost p) 0 * ‖testLp ℝ (source p) h‖ := by
  have hb := scalar_bound hp h.contDiff h.hasCompactSupport
  rw [← testLp_norm h,← Lp.enorm_toLp (scalar_mem hp h)] at hb
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal',toReal_enorm,toReal_enorm] at hn

/-- The scalar source operator `S_p`. -/
def S : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X) →L[ℝ]
    Lp X (ENNReal.ofReal p) (volume : Measure X) := extend (scalarMap hp) (source p)

theorem S_test (h : Test ℝ) : ⇑(S hp (testLp ℝ (source p) h)) =ᵐ[volume] grad (potential h) := by
  rw [S,extend_test (scalarMap_bound hp)]
  exact scalarMap_ae hp h

theorem S_unique (U : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X) →L[ℝ]
    Lp X (ENNReal.ofReal p) (volume : Measure X))
    (h : ∀ f : Test ℝ, ⇑(U (testLp ℝ (source p) f)) =ᵐ[volume] grad (potential f)) : U = S hp :=
  extend_unique (scalarMap_bound hp) U fun f => Lp.ext ((h f).trans (scalarMap_ae hp f).symm)

theorem S_bound (h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X)) :
    ‖S hp h‖ ≤ max (scalarCost p) 0 * ‖h‖ := extend_bound (scalarMap_bound hp) h

theorem S_curl (h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X)) : CurlFree (S hp h) := by
  intro a c φ hφ hk
  have hc : IsClosed {h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X) |
      ∫ x, S hp h x c * D a φ x = ∫ x, S hp h x a * D c φ x} :=
    isClosed_eq ((entry_continuous c (D_smooth a hφ).continuous (D_support a hk)).comp (S hp).continuous)
      ((entry_continuous a (D_smooth c hφ).continuous (D_support c hk)).comp (S hp).continuous)
  refine testLp_dense.induction (fun h hh => ?_) hc h
  obtain ⟨f,rfl⟩ := hh
  have he (i j : Fin 3) : ∫ x, S hp (testLp ℝ (source p) f) x i * D j φ x =
      ∫ x, grad (potential f) x i * D j φ x :=
    integral_congr_ae ((S_test hp f).mono fun x hx => by dsimp only; rw [hx])
  rw [he,he]
  exact grad_curl (potential_smooth f.contDiff f.hasCompactSupport) a c φ hφ hk

theorem S_divergence (h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X)) :
    Divergence (S hp h) h := by
  intro φ hφ hk
  have hc : IsClosed {h : Lp ℝ (ENNReal.ofReal (source p)) (volume : Measure X) |
      ∫ x, ∑ a, S hp h x a * D a φ x = -∫ x, h x * φ x} :=
    isClosed_eq ((gradient_continuous hφ hk).comp (S hp).continuous) (scalar_continuous hφ hk).neg
  refine testLp_dense.induction (fun h hh => ?_) hc h
  obtain ⟨f,rfl⟩ := hh
  have he : ∫ x, ∑ a, S hp (testLp ℝ (source p) f) x a * D a φ x =
      ∫ x, ∑ a, grad (potential f) x a * D a φ x :=
    integral_congr_ae ((S_test hp f).mono fun x hx => by dsimp only; rw [hx])
  have he' : ∫ x, testLp ℝ (source p) f x * φ x = ∫ x, f x * φ x :=
    integral_congr_ae ((testLp_ae f).mono fun x hx => by dsimp only; rw [hx])
  rw [he,he',grad_divergence (potential_smooth f.contDiff f.hasCompactSupport) φ hφ hk]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [laplacian_potential f.contDiff f.hasCompactSupport]

end Scalar

section Field

variable {p : ℝ} (hp : 1 < p)

theorem field_add {A B : Field} (hA : ContDiff ℝ ∞ A) (hAk : HasCompactSupport A)
    (hB : ContDiff ℝ ∞ B) (hBk : HasCompactSupport B) :
    field (fun x => A x + B x) = fun x => field A x + field B x := by
  have h (a : Fin 3) := potential_add (component_smooth hA a) (component_support hAk a)
    (component_smooth hB a) (component_support hBk a)
  have he : fieldPotential (fun x => A x + B x) = fun x => fieldPotential A x + fieldPotential B x := by
    funext x
    simp only [fieldPotential]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change D a (potential fun y => A y a + B y a) x = _
    rw [h,D_add (potential_smooth (component_smooth hA a) (component_support hAk a))
      (potential_smooth (component_smooth hB a) (component_support hBk a))]
  rw [field,he,grad_add (fieldPotential_smooth hA hAk) (fieldPotential_smooth hB hBk)]
  rfl

theorem field_smul (c : ℝ) {B : Field} (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    field (fun x => c • B x) = fun x => c • field B x := by
  have he : fieldPotential (fun x => c • B x) = fun x => c • fieldPotential B x := by
    funext x
    simp only [fieldPotential,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change D a (potential fun y => c • B y a) x = _
    rw [potential_smul,D_const_smul c (potential_smooth (component_smooth hB a) (component_support hk a))]
  rw [field,he,grad_smul c (fieldPotential_smooth hB hk)]
  rfl

include hp

theorem field_mem (B : Test X) : MemLp (field B) (ENNReal.ofReal p) volume :=
  ⟨(grad_smooth (fieldPotential_smooth B.contDiff B.hasCompactSupport)).continuous.aestronglyMeasurable,
    (field_bound B.contDiff B.hasCompactSupport hp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (B.continuous.memLp_of_hasCompactSupport B.hasCompactSupport).2)⟩

variable [Fact (1 ≤ ENNReal.ofReal p)]

/-- The divergence source on tests. -/
def fieldMap : Test X →ₗ[ℝ] Lp X (ENNReal.ofReal p) (volume : Measure X) where
  toFun B := (field_mem hp B).toLp _
  map_add' A B := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq
      (field_add A.contDiff A.hasCompactSupport B.contDiff B.hasCompactSupport))
  map_smul' c B := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (field_smul c B.contDiff B.hasCompactSupport))

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem fieldMap_ae (B : Test X) : ⇑(fieldMap hp B) =ᵐ[volume] field B := (field_mem hp B).coeFn_toLp

theorem fieldMap_bound (B : Test X) : ‖fieldMap hp B‖ ≤ 3 * C p * ‖testLp X p B‖ := by
  have hC : 0 ≤ 3 * C p := mul_nonneg zero_le_three (zero_le_one.trans (one_le_C p))
  have hb := field_bound B.contDiff B.hasCompactSupport hp
  rw [← testLp_norm B,← Lp.enorm_toLp (field_mem hp B)] at hb
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,toReal_enorm,toReal_enorm] at hn

/-- The divergence source operator `T_p`. -/
def T : Lp X (ENNReal.ofReal p) (volume : Measure X) →L[ℝ] Lp X (ENNReal.ofReal p) (volume : Measure X) :=
  extend (fieldMap hp) p

theorem T_test (B : Test X) : ⇑(T hp (testLp X p B)) =ᵐ[volume] field B := by
  rw [T,extend_test (fieldMap_bound hp)]
  exact fieldMap_ae hp B

theorem T_unique (U : Lp X (ENNReal.ofReal p) (volume : Measure X) →L[ℝ]
    Lp X (ENNReal.ofReal p) (volume : Measure X))
    (h : ∀ B : Test X, ⇑(U (testLp X p B)) =ᵐ[volume] field B) : U = T hp :=
  extend_unique (fieldMap_bound hp) U fun B => Lp.ext ((h B).trans (fieldMap_ae hp B).symm)

theorem T_norm : ‖T hp‖ ≤ 3 * C p :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_three (zero_le_one.trans (one_le_C p)))
    (extend_bound (fieldMap_bound hp))

theorem T_curl (B : Lp X (ENNReal.ofReal p) (volume : Measure X)) : CurlFree (T hp B) := by
  intro a c φ hφ hk
  have hc : IsClosed {B : Lp X (ENNReal.ofReal p) (volume : Measure X) |
      ∫ x, T hp B x c * D a φ x = ∫ x, T hp B x a * D c φ x} :=
    isClosed_eq ((entry_continuous c (D_smooth a hφ).continuous (D_support a hk)).comp (T hp).continuous)
      ((entry_continuous a (D_smooth c hφ).continuous (D_support c hk)).comp (T hp).continuous)
  refine testLp_dense.induction (fun h hh => ?_) hc B
  obtain ⟨f,rfl⟩ := hh
  have he (i j : Fin 3) : ∫ x, T hp (testLp X p f) x i * D j φ x = ∫ x, field f x i * D j φ x :=
    integral_congr_ae ((T_test hp f).mono fun x hx => by dsimp only; rw [hx])
  rw [he,he]
  exact field_curl f.contDiff f.hasCompactSupport a c φ hφ hk

theorem T_divergence (B : Lp X (ENNReal.ofReal p) (volume : Measure X)) :
    SameDivergence (T hp B) B := by
  intro φ hφ hk
  have hc : IsClosed {B : Lp X (ENNReal.ofReal p) (volume : Measure X) |
      ∫ x, ∑ a, T hp B x a * D a φ x = ∫ x, ∑ a, B x a * D a φ x} :=
    isClosed_eq ((gradient_continuous hφ hk).comp (T hp).continuous) (gradient_continuous hφ hk)
  refine testLp_dense.induction (fun h hh => ?_) hc B
  obtain ⟨f,rfl⟩ := hh
  have he : ∫ x, ∑ a, T hp (testLp X p f) x a * D a φ x = ∫ x, ∑ a, field f x a * D a φ x :=
    integral_congr_ae ((T_test hp f).mono fun x hx => by dsimp only; rw [hx])
  have he' : ∫ x, ∑ a, testLp X p f x a * D a φ x = ∫ x, ∑ a, f x a * D a φ x :=
    integral_congr_ae ((testLp_ae f).mono fun x hx => by dsimp only; rw [hx])
  rw [he,he']
  exact field_divergence f.contDiff f.hasCompactSupport φ hφ hk

end Field

end Curvature.Elliptic.Flat
