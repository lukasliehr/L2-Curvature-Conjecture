import Curvature.Coulomb.Window.Inclusions.Representatives
import Curvature.Recovery.LapseStep.Spatial

/-!
# Pointwise norms of the lapse

The end of the proof of Lemma `st:classical-lapse:recovery-step`. The class of `1 - n` is a path in
the space `X` of functions with two weak derivatives, hence a path of bounded continuous functions.
The gradient is a path in `H^{m+2}`, hence in `C_b^m`. The two together give the paths of `n` in all
`C_b^m`, for a finite order in time.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.LapseStep

open Connection.Buffer (Cb H join)
open Coulomb.Window (BoundedPath SobolevPath boundedPath_const energyOf_value energy_regular
  exists_partial lift_path one_bounded orderZero path_congr path_linear path_prod)
open Coulomb.Window.Inclusions (forgetDecay)
open Elliptic.WindowEnergy (Energy)
open Mixed (derivs unitIndex)
open Sobolev (Gradient axis classicalGradient)
open Weighted (JetIndex X degree)

local notation "PathOn" => Connection.Buffer.Path

/-- Bounded values and a gradient in `H^{r+2}` give a path in `C_b^r`, for every order in time. -/
theorem bounded_of_gradient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {a b : ℝ} {k : ℕ∞} (hab : a ≤ b) {f : ℝ → X → V} (r : ℕ)
    (hf : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) (h₀ : BoundedPath a b k 0 f)
    (h : SobolevPath a b k (r + 2) fun t => classicalGradient (f t)) : BoundedPath a b k r f := by
  obtain ⟨F₀, hF₀, he₀⟩ := h₀
  obtain ⟨D, hD, heD⟩ := h
  let P := Cb 0 V × H (r + 2) (Gradient 3 V)
  have hS (α : JetIndex r) : ∃ S : P →L[ℝ] (X →ᵇ V), ∀ t ∈ Icc a b,
      ⇑(S (F₀ t, D t)) = derivs axis α.val (f t) := by
    obtain ⟨α, hα⟩ := α
    induction α using Mixed.index_induction with
    | base =>
      refine ⟨(Cb.read (Connection.Buffer.zero 0)).comp (ContinuousLinearMap.fst ℝ _ _),
        fun t ht => ?_⟩
      change ⇑(Cb.read (Connection.Buffer.zero 0) (F₀ t)) = _
      rw [Cb.represents, he₀ t ht]
      rfl
    | step α i _ =>
      have hd : degree α ≤ r := by
        have h₁ := Weighted.mem_indices.mp hα
        rw [Weighted.degree_step] at h₁
        omega
      obtain ⟨S, hS⟩ := exists_partial (V := V) r ⟨α, Weighted.mem_indices.mpr hd⟩ i
      refine ⟨S.comp (ContinuousLinearMap.snd ℝ _ _), fun t ht => ?_⟩
      change ⇑(S (D t)) = derivs axis (α + unitIndex i) (f t)
      rw [hS (D t) (f t) (hf t ht) (heD t ht), add_comm]
  choose S hS using hS
  have hp : PathOn a b k fun t => join S (F₀ t, D t) := path_linear (path_prod hF₀ hD) (join S)
  have hm (t : ℝ) (ht : t ∈ Icc a b) : join S (F₀ t, D t) ∈ Cb r V :=
    Cb.mem ((hf t ht).of_le (mod_cast le_top)) fun α => hS α t ht
  classical
  let F : ℝ → Cb r V := fun t => if ht : t ∈ Icc a b then ⟨_, hm t ht⟩ else 0
  have hF (t : ℝ) (ht : t ∈ Icc a b) : (F t).val = join S (F₀ t, D t) := by
    change (if ht : t ∈ Icc a b then (⟨_, hm t ht⟩ : Cb r V) else 0).val = _
    rw [dif_pos ht]
  letI := FiniteDimensional.complete ℝ V
  refine ⟨F, lift_path (Cb r V).subtypeₗᵢ hab (path_congr hab hp hF), fun t ht => ?_⟩
  change ⇑((F t).val (Connection.Buffer.zero r)) = _
  rw [hF t ht]
  exact (hS (Connection.Buffer.zero r) t ht).trans (Mixed.derivs_zero _ _)

/-- An energy path with a gradient in `H¹` has bounded continuous representatives. -/
theorem order_zero {a b : ℝ} {k : ℕ∞} (hab : a ≤ b) {u : ℝ → Energy} (hu : PathOn a b k u)
    (hg : SobolevPath a b k 1 fun t => ⇑(u t).gradient) {f : ℝ → X → ℝ}
    (hf : ∀ t ∈ Icc a b, Continuous (f t)) (he : ∀ t ∈ Icc a b, ⇑(u t).value =ᵐ[volume] f t) :
    BoundedPath a b k 0 f := by
  obtain ⟨Y, hY, hy⟩ := energy_regular hab hu hg
  refine ⟨fun t => orderZero ℝ (forgetDecay ℝ (Elliptic.X.representativeL ℝ ℝ (Y t))),
    path_linear hY (((orderZero ℝ).comp (forgetDecay ℝ)).comp
      (Elliptic.X.representativeL ℝ ℝ)), fun t ht => ?_⟩
  refine ((Y t).representative_unique (hf t ht) ?_).symm
  rw [← energyOf_value, hy t ht]
  exact (he t ht).symm

/-- The lapse is a path in every `C_b^m`. -/
theorem lapse_bounded {a b : ℝ} {k : ℕ∞} (hab : a ≤ b) {u : ℝ → Energy} (hu : PathOn a b k u)
    {n : ℝ → X → ℝ} (hn : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (n t))
    (he : ∀ t ∈ Icc a b, ⇑(u t).value =ᵐ[volume] fun x => 1 - n t x)
    (hg : ∀ t ∈ Icc a b, ⇑(u t).gradient =ᵐ[volume] fun x => -classicalGradient (n t) x)
    (hD : ∀ m, SobolevPath a b k m fun t => classicalGradient (n t)) (m : ℕ) :
    BoundedPath a b k m n := by
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ ∞ fun x => 1 - n t x :=
    contDiff_const.sub (hn t ht)
  have hD' (q : ℕ) : SobolevPath a b k q fun t x => -classicalGradient (n t) x :=
    (hD q).linear (-ContinuousLinearMap.id ℝ _)
  have h₀ : BoundedPath a b k 0 fun t x => 1 - n t x :=
    order_zero hab hu (by
      obtain ⟨F, hF, h⟩ := hD' 1
      exact ⟨F, hF, fun t ht => (h t ht).trans (hg t ht).symm⟩)
        (fun t ht => (hs t ht).continuous) he
  have h₁ : BoundedPath a b k m fun t x => 1 - n t x :=
    bounded_of_gradient hab m hs h₀ ((hD' (m + 2)).congr fun t _ => funext gradient_one_sub)
  refine ((boundedPath_const (one_bounded m) a b).add
    (h₁.linear (-ContinuousLinearMap.id ℝ ℝ))).congr fun t _ => funext fun x => ?_
  change n t x = 1 + -(1 - n t x)
  ring

end Curvature.Recovery.LapseStep
