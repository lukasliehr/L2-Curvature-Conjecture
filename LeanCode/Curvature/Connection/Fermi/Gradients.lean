import Curvature.Coulomb.Window.ClassDerivative
import Curvature.Coulomb.Window.CoordinateValues
import Curvature.Coulomb.Window.Inclusions.Paths
import Curvature.Coulomb.Window.Inclusions.Representatives

/-!
# Gradient paths of products, compositions and logarithms

For Lemma `st:fd198-1:fermi-paths`. The gradient of a product or of a smooth function of a field is
a sum of bounded multipliers applied to the given gradients, so it is a path in every `H^r`. A path
in the space `X` of functions with first and second derivatives in `L²` is a path in `C_b⁰` and in
`L⁶` through the continuous representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Fermi

open Coulomb (mapL mapL_ae mapL_closure mapX_exists formMap weakGradient_map)
open Coulomb.Window (BoundedPath SobolevPath LebesguePath orderZero path_linear path_add path_sum
  graph_path)
open Coulomb.Window.Inclusions (forgetDecay)
open Elliptic (Form L2Field)
open Sobolev (axis classicalGradient Gradient)
open Sobolev.Homogeneous (gradientClosure)
open Weighted (X)

variable {a b : ℝ} {k : ℕ∞} {r : ℕ}

section Gradients

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The gradients form a path if their components do. -/
theorem gradient_of_partials {f : ℝ → X → V}
    (h : ∀ i, SobolevPath a b k r fun t x => fderiv ℝ (f t) x (axis i)) :
    SobolevPath a b k r fun t => classicalGradient (f t) := by
  let T (i : Fin 3) : V →L[ℝ] Gradient 3 V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => V) i)
  have hh := SobolevPath.sum Finset.univ fun i _ => (h i).linear (T i)
  refine hh.congr fun t _ => funext fun x => PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine ((Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans
    ?_).symm
  · exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => V) hi.symm _
  · exact Pi.single_eq_same (M := fun _ : Fin 3 => V) j _

/-- The gradient of a bilinear product. -/
theorem gradient_apply₂ (T : U →L[ℝ] V →L[ℝ] W) {f : ℝ → X → U} {g : ℝ → X → V}
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) (hg : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (g t))
    (hf₀ : BoundedPath a b k r f) (hg₀ : BoundedPath a b k r g)
    (hf₁ : SobolevPath a b k r fun t => classicalGradient (f t))
    (hg₁ : SobolevPath a b k r fun t => classicalGradient (g t)) :
    SobolevPath a b k r fun t => classicalGradient fun x => T (f t x) (g t x) := by
  refine gradient_of_partials fun i => ?_
  have h₁ := SobolevPath.apply₂ T hf₀ (hg₁.component i)
  have h₂ := SobolevPath.apply₂ T.flip hg₀ (hf₁.component i)
  refine (h₁.add h₂).congr fun t ht => funext fun x => ?_
  have hd := (T.hasFDerivAt_of_bilinear ((hf t ht).differentiable (by simp) x).hasFDerivAt
    ((hg t ht).differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : X →L[ℝ] W => L (axis i)) hd

/-- The gradient of a smooth function of a field. -/
theorem gradient_comp {Ψ : U → W} (hΨ : ContDiff ℝ ∞ Ψ) {f : ℝ → X → U}
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) (hf₀ : BoundedPath a b k r f)
    (hf₁ : SobolevPath a b k r fun t => classicalGradient (f t)) :
    SobolevPath a b k r fun t => classicalGradient fun x => Ψ (f t x) := by
  refine gradient_of_partials fun i => ?_
  have h := SobolevPath.apply₂ (ContinuousLinearMap.id ℝ (U →L[ℝ] W))
    (hf₀.comp (hΨ.fderiv_right (m := ∞) (by simp))) (hf₁.component i)
  refine h.congr fun t ht => funext fun x => ?_
  have hd := ((hΨ.differentiable (by simp) (f t x)).hasFDerivAt.comp x
    ((hf t ht).differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun L : X →L[ℝ] W => L (axis i)) hd

end Gradients

section Logarithm

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The functions `φ t` represent a path of class `Cᵏ` in the space `X`. -/
def EllipticPath (a b : ℝ) (k : ℕ∞) (φ : ℝ → X → V) : Prop :=
  ∃ Φ : ℝ → Elliptic.X ℝ V, Buffer.Path a b k Φ ∧ ∀ t ∈ Icc a b, (Φ t).value =ᵐ[volume] φ t

variable {φ : ℝ → X → V}

/-- The continuous representatives of a path in `X` form a path in `C_b⁰`. -/
theorem EllipticPath.bounded (h : EllipticPath a b k φ) (hc : ∀ t ∈ Icc a b, Continuous (φ t)) :
    BoundedPath a b k 0 φ := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun t => orderZero V (forgetDecay V (Elliptic.X.representativeL ℝ V (Φ t))),
    path_linear hΦ (((orderZero V).comp (forgetDecay V)).comp (Elliptic.X.representativeL ℝ V)),
    fun t ht => ?_⟩
  exact ((Φ t).representative_unique (hc t ht) (he t ht).symm).symm

/-- The values of a path in `X` form a path in `L⁶`. -/
theorem EllipticPath.six (h : EllipticPath a b k φ) : LebesguePath 6 a b k φ := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨fun t => (Φ t).value, path_linear hΦ (Elliptic.X.valueL ℝ V), he⟩

theorem EllipticPath.congr {ψ : ℝ → X → V} (h : EllipticPath a b k φ)
    (he : ∀ t ∈ Icc a b, φ t = ψ t) : EllipticPath a b k ψ := by
  obtain ⟨Φ, hΦ, h⟩ := h
  exact ⟨Φ, hΦ, fun t ht => he t ht ▸ h t ht⟩

/-- A linear map of the values acts on paths in `X`. -/
theorem EllipticPath.linear (hab : a ≤ b) (h : EllipticPath a b k φ) (T : V →L[ℝ] W) :
    EllipticPath a b k fun t x => T (φ t x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  let R : Sobolev.Homogeneous.Space ℝ V →L[ℝ] Sobolev.Homogeneous.Space ℝ W :=
    ((mapL T).comp (gradientClosure ℝ V).subtypeL).codRestrict (gradientClosure ℝ W)
      fun x => mapL_closure T x.property
  obtain ⟨Ψ, hΨ, hb⟩ := graph_path (gradientClosure ℝ W).subtypeL hab
    (path_linear hΦ (R.comp (Elliptic.previousSlot (gradientClosure ℝ V).subtypeL)))
    (path_linear hΦ ((mapL (formMap T)).comp (Elliptic.X.hessianL ℝ V))) fun t _ =>
      Elliptic.WeakGradient.congr_top (weakGradient_map (T := formMap T) (Φ t).weak_second)
        (mapL_ae T (Φ t).gradient).symm (mapL_ae (formMap T) (Φ t).hessian).symm
  let Ψ₁ : ℝ → Elliptic.X ℝ W := Ψ
  refine ⟨Ψ₁, hΨ, fun t ht => ?_⟩
  obtain ⟨u, hu, hg⟩ := mapX_exists T (Φ t)
  have h₁ : (Ψ₁ t).base = u.base := Subtype.ext ((congrArg Subtype.val (hb t ht)).trans hg.symm)
  have h₂ : (Ψ₁ t).value = u.value := congrArg (Sobolev.Homogeneous.J ℝ) h₁
  rw [h₂]
  refine hu.trans ?_
  filter_upwards [he t ht] with x hx
  rw [Function.comp_apply, hx]

theorem EllipticPath.add {ψ : ℝ → X → V} (h : EllipticPath a b k φ) (h' : EllipticPath a b k ψ) :
    EllipticPath a b k fun t x => φ t x + ψ t x := by
  obtain ⟨Φ, hΦ, he⟩ := h
  obtain ⟨Ψ, hΨ, he'⟩ := h'
  refine ⟨fun t => Φ t + Ψ t, path_add hΦ hΨ, fun t ht => ?_⟩
  have h₁ : (Φ t + Ψ t).value = (Φ t).value + (Ψ t).value :=
    map_add (Elliptic.X.valueL ℝ V) (Φ t) (Ψ t)
  rw [h₁]
  filter_upwards [Lp.coeFn_add (Φ t).value (Ψ t).value, he t ht, he' t ht] with x h₂ h₃ h₄
  rw [h₂, Pi.add_apply, h₃, h₄]

theorem ellipticPath_zero : EllipticPath a b k fun _ (_ : X) => (0 : V) :=
  ⟨fun _ => 0, Coulomb.Window.path_const 0 a b, fun _ _ => by
    have h₁ : (0 : Elliptic.X ℝ V).value = 0 := map_zero (Elliptic.X.valueL ℝ V)
    rw [h₁]
    exact Lp.coeFn_zero _ _ _⟩

theorem EllipticPath.sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → X → V}
    (h : ∀ i ∈ s, EllipticPath a b k (φ i)) : EllipticPath a b k fun t x => ∑ i ∈ s, φ i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ellipticPath_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Logarithm

end Curvature.Connection.Fermi
