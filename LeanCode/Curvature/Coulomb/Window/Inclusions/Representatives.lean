import Curvature.Coulomb.Window.BoundedDerivatives
import Curvature.Coulomb.Window.Evaluation
import Curvature.Coulomb.Window.Inclusions.Second
import Curvature.Harmonic.Finish.Energy.Regular

/-!
# Smooth representatives of energy classes and jets

Lemma `st:fd007-1:window-representatives`. An energy path whose gradient is a path in `H¹` is a path
in the space `X`, which embeds into the continuous functions vanishing at infinity. Together with
the paths of the gradient in all `H^m` this gives paths in all `C_b^r`, so the representatives are
smooth on the closed slab. Evaluation at a point is bounded on `X`, so the time derivatives in the
energy space are represented by the pointwise ones.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Connection
open Connection.Buffer (Cb H)
open Inclusions (forgetDecay)
open Elliptic (Form Hessian L2Field WeakGradient)
open Elliptic.WindowEnergy (Energy)
open Sobolev (axis classicalGradient HasL2Partials MultiIndex)
open Sobolev.Homogeneous (equivalence gradientClosure DotH1)
open Weighted (X)

/-- Bounded linear maps commute with the iterated time derivatives. -/
theorem iterated_linear {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {y : ℝ → Y}
    (hy : ContDiffOn ℝ ∞ y I) (L : Y →L[ℝ] Z) (k : ℕ) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin k (fun s => L (y s)) I t = L (iteratedDerivWithin k y I t) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) Z => M fun _ => 1)
    (L.iteratedFDerivWithin_comp_left (hy t ht) hI ht (i := k) (mod_cast le_top))

section OrderZero

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounded continuous functions as elements of `C_b⁰`. -/
def orderZero : (X →ᵇ V) →L[ℝ] Cb 0 V :=
  (Buffer.join (r := 0) fun _ => ContinuousLinearMap.id ℝ (X →ᵇ V)).codRestrict (Cb 0 V)
    fun _ _ h => (Nat.not_lt_zero _ h).elim

variable {V}

theorem orderZero_field (f : X →ᵇ V) : Cb.field (orderZero V f) = f := rfl

end OrderZero

/-! ### Paths in the space `X` -/

/-- The energy part of an element of `X`. -/
def energyOf : Elliptic.X ℝ ℝ →L[ℝ] Energy :=
  ((equivalence ℝ ℝ).toContinuousLinearEquiv : _ →L[ℝ] Energy).comp
    (Elliptic.previousSlot (gradientClosure ℝ ℝ).subtypeL)

theorem energyOf_value (x : Elliptic.X ℝ ℝ) : (energyOf x).value = x.value := x.dot_value

variable {a b : ℝ} {k : ℕ∞} {u : ℝ → Energy}

/-- Paths of the two parts give a path in the graph of the weak derivative. -/
theorem graph_path {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (D : A →L[ℝ] L2Field W) (hab : a ≤ b) {y : ℝ → A} (hy : Buffer.Path a b k y)
    {z : ℝ → L2Field (Form W)} (hz : Buffer.Path a b k z)
    (hw : ∀ t ∈ Icc a b, WeakGradient ⊤ (D (y t)) (z t)) :
    ∃ Y : ℝ → Elliptic.derivativeGraph D, Buffer.Path a b k Y ∧
      ∀ t ∈ Icc a b, Elliptic.previousSlot D (Y t) = y t := by
  let S : (A × L2Field (Form W)) →L[ℝ] WithLp 1 (A × L2Field (Form W)) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ A (L2Field (Form W))).symm.toContinuousLinearMap
  have hp : Buffer.Path a b k fun t => S (y t, z t) := path_linear (path_prod hy hz) S
  have hm (t : ℝ) (ht : t ∈ Icc a b) : S (y t, z t) ∈ Elliptic.derivativeGraph D := hw t ht
  classical
  let Y : ℝ → Elliptic.derivativeGraph D := fun t =>
    if ht : t ∈ Icc a b then ⟨S (y t, z t), hm t ht⟩ else 0
  have hY (t : ℝ) (ht : t ∈ Icc a b) : (Y t).val = S (y t, z t) := by
    change (if ht : t ∈ Icc a b then (⟨S (y t, z t), hm t ht⟩ : Elliptic.derivativeGraph D)
      else 0).val = _
    rw [dif_pos ht]
  refine ⟨Y, lift_path (Elliptic.derivativeGraph D).subtypeₗᵢ hab (path_congr hab hp hY),
    fun t ht => ?_⟩
  change (Y t).val.fst = y t
  rw [hY t ht]
  rfl

/-- An energy path whose gradient is a path in `H¹` is a path in `X`. -/
theorem energy_regular (hab : a ≤ b) (hu : Buffer.Path a b k u)
    (hg : SobolevPath a b k 1 fun t => (u t).gradient) :
    ∃ Y : ℝ → Elliptic.X ℝ ℝ, Buffer.Path a b k Y ∧ ∀ t ∈ Icc a b, energyOf (Y t) = u t := by
  obtain ⟨G, hG, he⟩ := hg
  let R : Energy →L[ℝ] Sobolev.Homogeneous.Space ℝ ℝ :=
    ((equivalence ℝ ℝ).symm.toContinuousLinearEquiv : Energy →L[ℝ] _)
  obtain ⟨Y, hY, h⟩ := graph_path (gradientClosure ℝ ℝ).subtypeL hab (path_linear hu R)
    (path_linear hG (gradientMap (Form ℝ))) fun t ht => by
      have h₁ : H.value 1 (G t) = (u t).gradient := Lp.ext (he t ht)
      have h₂ := gradientMap_weak (G t)
      rw [h₁] at h₂
      exact h₂
  refine ⟨Y, hY, fun t ht => ?_⟩
  rw [energyOf, ContinuousLinearMap.comp_apply, h t ht]
  exact (equivalence ℝ ℝ).apply_symm_apply (u t)

/-- The value of the continuous representative at a point, as a bounded functional on `X`. -/
def evaluate (x : X) : Elliptic.X ℝ ℝ →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((forgetDecay ℝ).comp (Elliptic.X.representativeL ℝ ℝ))

theorem evaluate_apply (x : X) (y : Elliptic.X ℝ ℝ) : evaluate x y = y.representative x := rfl

/-! ### The representatives -/

/-- An energy family with all orders of the gradient. For positive length these are smooth paths,
and on a singleton interval they are the memberships at the single time. -/
structure EnergyPath (a b : ℝ) (u : ℝ → Energy) : Prop where
  energy : Buffer.Path a b ⊤ u
  gradient : ∀ m, SobolevPath a b ⊤ m fun t => (u t).gradient

/-- The functions `f t` are the smooth representatives of the energy classes `u t`. -/
def Represents (a b : ℝ) (u : ℝ → Energy) (f : ℝ → X → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t) ∧ f t =ᵐ[volume] (u t).value

namespace EnergyPath

variable {f : ℝ → X → ℝ}

theorem partials (h : EnergyPath a b u) {t : ℝ} (ht : t ∈ Icc a b) (m : ℕ) :
    HasL2Partials m (u t).gradient := by
  obtain ⟨G, -, he⟩ := h.gradient m
  exact (H.exists_iff m _).mp ⟨G t, Lp.ext (he t ht)⟩

theorem exists_unique (h : EnergyPath a b u) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃! f : X → ℝ, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (u t).value := by
  obtain ⟨f, hf, he, -⟩ := Harmonic.Finish.Energy.representative (h.partials ht)
  exact ⟨f, ⟨hf, he⟩, fun g hg => (Continuous.ae_eq_iff_eq volume hg.1.continuous
    hf.continuous).mp (hg.2.trans he.symm)⟩

/-- The classical gradient represents the gradient of the energy class. -/
theorem gradient_ae (h : EnergyPath a b u) (hf : Represents a b u f) {t : ℝ} (ht : t ∈ Icc a b) :
    classicalGradient (f t) =ᵐ[volume] (u t).gradient := by
  obtain ⟨g, hg, he, hd⟩ := Harmonic.Finish.Energy.representative (h.partials ht)
  rwa [(h.exists_unique ht).unique (hf t ht) ⟨hg, he⟩]

/-- The representatives form paths in all the spaces `C_b^r`. -/
theorem bounded (h : EnergyPath a b u) (hab : a ≤ b) (hf : Represents a b u f) (r : ℕ) :
    BoundedPath a b ⊤ r f := by
  obtain ⟨Y, hY, hu⟩ := energy_regular hab h.energy (h.gradient 1)
  refine bounded_slices hab (fun t ht => (hf t ht).1)
    ⟨fun t => orderZero ℝ (forgetDecay ℝ (Elliptic.X.representativeL ℝ ℝ (Y t))),
      path_linear hY (((orderZero ℝ).comp (forgetDecay ℝ)).comp
        (Elliptic.X.representativeL ℝ ℝ)), fun t ht => ?_⟩
    (fun q => ?_) r
  · refine ((Y t).representative_unique (hf t ht).1.continuous ?_).symm
    rw [← energyOf_value, hu t ht]
    exact (hf t ht).2
  · obtain ⟨G, hG, he⟩ := h.gradient q
    exact ⟨G, hG, fun t ht => (he t ht).trans (h.gradient_ae hf ht).symm⟩

theorem smooth (h : EnergyPath a b u) (hab : a < b) (hf : Represents a b u f) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc a b ×ˢ univ) :=
  slab_smooth hab (h.bounded hab.le hf)

/-- The pointwise time derivatives represent the derivatives in the energy space. -/
theorem time_derivatives (h : EnergyPath a b u) (hab : a < b) (hf : Represents a b u f) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (fun x => iteratedDerivWithin k (fun s => f s x) (Icc a b) t) =ᵐ[volume]
      (iteratedDerivWithin k u (Icc a b) t).value := by
  obtain ⟨Y, hY, hu⟩ := energy_regular hab.le h.energy (h.gradient 1)
  rw [Buffer.Path, if_neg hab.ne] at hY
  have hI := uniqueDiffOn_Icc hab
  have h₁ (x : X) : iteratedDerivWithin k (fun s => f s x) (Icc a b) t =
      (iteratedDerivWithin k Y (Icc a b) t).representative x := by
    refine (iteratedDerivWithin_congr (fun s hs => ?_) ht).trans
      (iterated_linear hI hY (evaluate x) k ht)
    refine congrFun ((Y s).representative_unique (hf s hs).1.continuous ?_) x
    rw [← energyOf_value, hu s hs]
    exact (hf s hs).2
  have h₂ : iteratedDerivWithin k u (Icc a b) t =
      energyOf (iteratedDerivWithin k Y (Icc a b) t) :=
    (iteratedDerivWithin_congr (fun s hs => (hu s hs).symm) ht).trans
      (iterated_linear hI hY energyOf k ht)
  rw [h₂, energyOf_value]
  exact (EventuallyEq.of_eq (funext h₁)).trans (Elliptic.X.representative_ae _)

/-- The pointwise time derivatives are smooth in space. -/
theorem time_smooth (h : EnergyPath a b u) (hab : a < b) (hf : Represents a b u f) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ fun x => iteratedDerivWithin k (fun s => f s x) (Icc a b) t := by
  have hs := (mixed_smooth hab (h.smooth hab hf) k 0).comp
    (contDiffOn_const.prodMk contDiffOn_id) (s := univ) (f := fun x : X => (t, x))
    fun _ _ => ⟨ht, mem_univ _⟩
  have he : (fun x => iteratedDerivWithin k (fun s => f s x) (Icc a b) t) =
      mixed a b (fun z => f z.1 z.2) k 0 ∘ fun x : X => (t, x) := by
    funext x
    simp only [Function.comp_apply, mixed, Mixed.derivs_zero]
  rw [he]
  exact contDiffOn_univ.mp hs

end EnergyPath

/-- **Lemma `st:fd007-1:window-representatives`.** Every class of the family has a unique smooth
representative. For positive length the representatives are smooth on the closed slab, all mixed
derivatives are continuous there, and the smooth representatives of the time derivatives in the
energy space are the pointwise time derivatives. -/
theorem window_representatives (h : EnergyPath a b u) :
    (∀ t ∈ Icc a b, ∃! f : X → ℝ, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (u t).value) ∧
      ∀ f : ℝ → X → ℝ, Represents a b u f → a < b →
        ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) (Icc a b ×ˢ univ) ∧
        (∀ (k : ℕ) (α : MultiIndex 3),
          ContinuousOn (mixed a b (fun z => f z.1 z.2) k α) (Icc a b ×ˢ univ) ∧
          ∀ t ∈ Icc a b, ∀ x : X, HasDerivWithinAt
            (fun s => mixed a b (fun z => f z.1 z.2) k α (s, x))
            (mixed a b (fun z => f z.1 z.2) (k + 1) α (t, x)) (Icc a b) t) ∧
        ∀ k : ℕ, Represents a b (iteratedDerivWithin k u (Icc a b))
          fun t x => iteratedDerivWithin k (fun s => f s x) (Icc a b) t := by
  refine ⟨fun t ht => h.exists_unique ht, fun f hf hlt => ?_⟩
  have hs := h.smooth hlt hf
  exact ⟨hs, fun k α => ⟨(mixed_smooth hlt hs k α).continuousOn, fun t ht x =>
    mixed_hasDeriv hlt hs k α ht x⟩, fun k t ht =>
      ⟨h.time_smooth hlt hf k ht, h.time_derivatives hlt hf k ht⟩⟩

end Curvature.Coulomb.Window
