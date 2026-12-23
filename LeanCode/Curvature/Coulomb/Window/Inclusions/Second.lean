import Curvature.Connection.Buffer.Derivatives
import Curvature.Coulomb.Window.Graph
import Curvature.Coulomb.Window.Inclusions.Power
import Curvature.Sobolev.Multipliers.Classical

/-!
# Bounded inclusions for two Sobolev derivatives

Lemma `st:fd007-1:H2-inclusions`. The list of weak partials through order two of a class in `H²`
contains its ordered gradient and Hessian arrays. With the Sobolev inclusion they give a point of
the space `X`, hence the representative in `C₀`, its class in `L^∞` and, by interpolation with `L²`,
the classes in every `L^p` with `2 ≤ p`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window.Inclusions

open Connection.Buffer (H zero)
open Elliptic (H1 Form Hessian L2Field L6Field WeakGradient WeakHessian)
open Sobolev (axis HasWeakDeriv HasWeakPartial MultiIndex)
open Sobolev.Multipliers (LInf)
open Weighted (JetIndex degree)
open Einstein.Iteration (boundedClass boundedClass_ae)

/-! ### Assembling three classes -/

section Assemble

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Three square integrable classes as the entries of one class of forms. -/
def assemble : (Fin 3 → L2Field W) →L[ℝ] L2Field (Form W) :=
  ∑ i, ((slotL W i).compLpL 2 volume).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => L2Field W) i)

variable {W}

theorem assemble_ae (w : Fin 3 → L2Field W) :
    ⇑(assemble W w) =ᵐ[volume] fun x => WithLp.toLp 2 fun i => w i x := by
  rw [assemble, _root_.sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin 3) := (slotL W i).coeFn_compLp (w i)
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [Finset.sum_apply, ← sum_slotL]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem slotL_norm (i : Fin 3) : ‖slotL W i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]
    exact (PiLp.norm_single 2 (fun _ : Fin 3 => W) i w).le

theorem assemble_norm (w : Fin 3 → L2Field W) : ‖assemble W w‖ ≤ ∑ i, ‖w i‖ := by
  rw [assemble, _root_.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((slotL W i).norm_compLp_le (w i)).trans ?_
  exact (mul_le_mul_of_nonneg_right (slotL_norm i) (norm_nonneg _)).trans_eq (one_mul _)

end Assemble

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem degree_single (i : Fin 3) : degree (Pi.single i 1 : MultiIndex 3) = 1 := by
  simp [degree, Finset.sum_pi_single']

/-- The class and its first derivatives, as an element of `H¹`. -/
def firstPart : H 2 V →L[ℝ] H 1 V :=
  H.derivative (β := (0 : MultiIndex 3)) (by rw [Weighted.degree_zero]; norm_num)

/-- One first derivative as an element of `H¹`. -/
def derivativePart (i : Fin 3) : H 2 V →L[ℝ] H 1 V :=
  H.derivative (β := (Pi.single i 1 : MultiIndex 3)) (by rw [degree_single])

/-- The ordered gradient array. -/
def gradientL : H 2 V →L[ℝ] L2Field (Form V) := (gradientMap V).comp (firstPart V)

/-- The ordered Hessian array. -/
def hessianL : H 2 V →L[ℝ] L2Field (Hessian V) :=
  (assemble (Form V)).comp
    (ContinuousLinearMap.pi fun i => (gradientMap V).comp (derivativePart V i))

variable {V}

theorem firstPart_value (u : H 2 V) : H.value 1 (firstPart V u) = H.value 2 u := by
  have h : HasWeakPartial ⊤ (0 : MultiIndex 3) (H.value 2 u) (H.value 1 (firstPart V u)) :=
    H.derivative_weak _ u
  refine Lp.ext ?_
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using!
    (Sobolev.weakPartial_zero_iff.mp h).2

theorem gradient_weak (u : H 2 V) : WeakGradient ⊤ (H.value 2 u) (gradientL V u) := by
  rw [← firstPart_value u]
  exact gradientMap_weak (firstPart V u)

theorem derivativePart_weak (i : Fin 3) (u : H 2 V) :
    HasWeakDeriv volume ⊤ [axis i] (H.value 2 u) (H.value 1 (derivativePart V i u)) := by
  have h : HasWeakPartial ⊤ (Pi.single i 1 : MultiIndex 3) (H.value 2 u)
      (H.value 1 (derivativePart V i u)) := H.derivative_weak _ u
  rwa [HasWeakPartial, first_directions] at h

theorem hessianL_ae (u : H 2 V) : ⇑(hessianL V u) =ᵐ[volume]
    fun x => WithLp.toLp 2 fun i => gradientMap V (derivativePart V i u) x :=
  assemble_ae (W := Form V) fun i => gradientMap V (derivativePart V i u)

theorem hessian_ordered (u : H 2 V) : WeakHessian ⊤ (H.value 2 u) (hessianL V u) := by
  intro i j
  have h := (derivativePart_weak i u).append ((gradientMap_weak (derivativePart V i u)).2 j)
  refine h.congr EventuallyEq.rfl (ae_restrict_of_ae ?_)
  filter_upwards [hessianL_ae u] with x hx
  rw [hx]

theorem hessian_weak (u : H 2 V) : WeakGradient ⊤ (gradientL V u) (hessianL V u) :=
  (Elliptic.weak_hessian_eq (gradient_weak u)
    (((Lp.memLp (gradientL V u)).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    (((Lp.memLp (hessianL V u)).locallyIntegrable (by norm_num)).locallyIntegrableOn _)).mp
      (hessian_ordered u)

/-- The class in `L⁶` given by the Sobolev inclusion. -/
def six (u : H 2 V) : L6Field V := (toGraph V (firstPart V u)).six

theorem six_ae (u : H 2 V) : ⇑(six u) =ᵐ[volume] ⇑(H.value 2 u) := by
  have h : (toGraph V (firstPart V u)).value = H.value 2 u := firstPart_value u
  have he := (toGraph V (firstPart V u)).six_ae
  rw [h] at he
  exact he

/-- The gradient lies in the energy space, and the class is its homogeneous primitive. -/
theorem exists_energy (u : H 2 V) : ∃ x : Sobolev.Homogeneous.Space ℝ V,
    Sobolev.Homogeneous.J ℝ x = six u ∧ x.val = gradientL V u :=
  Sobolev.Homogeneous.exists_preimage ℝ _ _
    (Elliptic.WeakGradient.congr_top (gradient_weak u) (six_ae u).symm EventuallyEq.rfl)

theorem gradient_mem (u : H 2 V) : gradientL V u ∈ Sobolev.Homogeneous.gradientClosure ℝ V := by
  obtain ⟨x, -, hx⟩ := exists_energy u
  rw [← hx]
  exact x.property

variable (V) in
/-- The gradient as an element of the energy space. -/
def energyPart : H 2 V →L[ℝ] Sobolev.Homogeneous.Space ℝ V :=
  (gradientL V).codRestrict (Sobolev.Homogeneous.gradientClosure ℝ V) gradient_mem

theorem energyPart_ae (u : H 2 V) :
    ⇑(Sobolev.Homogeneous.J ℝ (energyPart V u)) =ᵐ[volume] ⇑(H.value 2 u) := by
  obtain ⟨x, hv, hx⟩ := exists_energy u
  have he : energyPart V u = x := Subtype.ext hx.symm
  rw [he, hv]
  exact six_ae u

variable (V) in
/-- The pair of the gradient and the Hessian with the sum norm. -/
def graphPart : H 2 V →L[ℝ] WithLp 1 (Sobolev.Homogeneous.Space ℝ V × L2Field (Hessian V)) :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ (Sobolev.Homogeneous.Space ℝ V)
    (L2Field (Hessian V))).symm.toContinuousLinearMap).comp ((energyPart V).prod (hessianL V))

theorem graphPart_mem (u : H 2 V) :
    graphPart V u ∈ Elliptic.derivativeGraph (Sobolev.Homogeneous.gradientClosure ℝ V).subtypeL :=
  hessian_weak u

variable (V) in
/-- The bounded inclusion of `H²` into `X`. -/
def toX : H 2 V →L[ℝ] Elliptic.X ℝ V :=
  (graphPart V).codRestrict
    (Elliptic.derivativeGraph (Sobolev.Homogeneous.gradientClosure ℝ V).subtypeL) graphPart_mem

theorem toX_base (u : H 2 V) : (toX V u).base = energyPart V u := rfl

theorem toX_gradient (u : H 2 V) : (toX V u).gradient = gradientL V u := rfl

theorem toX_hessian (u : H 2 V) : (toX V u).hessian = hessianL V u := rfl

theorem toX_value (u : H 2 V) : ⇑(toX V u).value =ᵐ[volume] ⇑(H.value 2 u) := energyPart_ae u

theorem toX_injective : Function.Injective (toX V) := by
  intro u v h
  have h₁ := toX_value u
  rw [h] at h₁
  exact H.ext (Lp.ext (h₁.symm.trans (toX_value v)))

variable (V) in
/-- Continuous functions vanishing at infinity as bounded functions. -/
def forgetDecay : ZeroAtInftyContinuousMap Weighted.X V →L[ℝ] Weighted.X →ᵇ V :=
  LinearMap.mkContinuous
    { toFun := fun f => f.toBCF
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    fun f => by
      rw [one_mul]
      exact ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.le

variable (V) in
/-- The representative of an `H²` class in `C₀`. -/
def toC₀ : H 2 V →L[ℝ] ZeroAtInftyContinuousMap Weighted.X V :=
  (Elliptic.X.representativeL ℝ V).comp (toX V)

theorem toC₀_ae (u : H 2 V) : ⇑(toC₀ V u) =ᵐ[volume] ⇑(H.value 2 u) :=
  (toX V u).representative_ae.trans (toX_value u)

variable (V) in
/-- The bounded inclusion of `H²` into `L^∞`. -/
def toInf : H 2 V →L[ℝ] LInf V := (boundedClass.comp (forgetDecay V)).comp (toC₀ V)

theorem toInf_ae (u : H 2 V) : ⇑(toInf V u) =ᵐ[volume] ⇑(H.value 2 u) :=
  (boundedClass_ae (forgetDecay V (toC₀ V u))).trans (toC₀_ae u)

variable (V) in
/-- The bounded inclusion of `H²` into `L²`, the order zero entry. -/
def toSquare : H 2 V →L[ℝ] Lp V 2 (volume : Measure Weighted.X) := H.value 2

theorem toSquare_inf (u : H 2 V) : ⇑(toSquare V u) =ᵐ[volume] ⇑(toInf V u) := (toInf_ae u).symm

variable (V) in
/-- The bounded inclusion of `H²` into `L^p`, `2 ≤ p ≤ ∞`. -/
def toPower (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    H 2 V →L[ℝ] Lp V p (volume : Measure Weighted.X) :=
  powerMap (μ := (volume : Measure Weighted.X)) (F := H 2 V) (W := V) (toSquare V) (toInf V)
    toSquare_inf p hp

theorem toPower_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) (u : H 2 V) :
    ⇑(toPower V p hp u) =ᵐ[volume] ⇑(H.value 2 u) :=
  powerMap_ae (toSquare V) (toInf V) toSquare_inf p hp u

/-- **Lemma `st:fd007-1:H2-inclusions`.** The bounded linear maps `toX`, `toSquare`, `toPower` at
the exponents 3 and 7, and `toInf` do not change the class, and `X.representativeL` is the bounded
linear map to the unique continuous representative in `C₀`. -/
theorem second_inclusions (h₃ : Fact (1 ≤ (3 : ℝ≥0∞))) (h₇ : Fact (1 ≤ (7 : ℝ≥0∞))) :
    (∀ u : H 2 V, ⇑(toX V u).value =ᵐ[volume] ⇑(H.value 2 u)) ∧
      (∀ u : H 2 V, ⇑(toSquare V u) =ᵐ[volume] ⇑(H.value 2 u)) ∧
      (∀ u : H 2 V, ⇑(toPower V 3 (by norm_num) u) =ᵐ[volume] ⇑(H.value 2 u)) ∧
      (∀ u : H 2 V, ⇑(toPower V 7 (by norm_num) u) =ᵐ[volume] ⇑(H.value 2 u)) ∧
      (∀ u : H 2 V, ⇑(toInf V u) =ᵐ[volume] ⇑(H.value 2 u)) ∧
      ∀ u : Elliptic.X ℝ V, ⇑(Elliptic.X.representativeL ℝ V u) =ᵐ[volume] ⇑u.value ∧
        ∀ v : Weighted.X → V, Continuous v → v =ᵐ[volume] ⇑u.value →
          v = ⇑(Elliptic.X.representativeL ℝ V u) :=
  ⟨toX_value, fun _ => .rfl, toPower_ae 3 _, toPower_ae 7 _, toInf_ae, fun u =>
    ⟨u.representative_ae, fun _ hv he => u.representative_unique hv he⟩⟩

end Curvature.Coulomb.Window.Inclusions
