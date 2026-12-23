import Curvature.Coulomb.Setting.Values
import Curvature.Coulomb.Window.Inclusions.Paths
import Curvature.Elliptic.GradientEstimates
import Curvature.Elliptic.WindowEnergy
import Curvature.Hilbert.ParameterInverse.Basic
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Time derivatives of an elliptic gradient in higher norms

Lemma `st:fd007-1:gradient-continuity`. Each weak derivative of the solution solves the same
coercive equation with a source built from the data and the lower derivatives of the gradient. The
inverse of a path of operators is a path, so by induction every derivative of the gradient is a path
in `L²`. The projection of the list of derivatives onto the graph gives the path in the Sobolev
space.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Elliptic.WindowEnergy
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Elliptic (Mat Point L2Field)
open Elliptic.WindowEnergy (Energy Dual Coeff operator gradientPair Bounds)
open Elliptic.QuotientEnergy (act along Equation)
open Elliptic.GradientEstimates (jet P Identity correction source Coefficients)
open Elliptic.DifferenceQuotient (matrixAction matrix_bound)
open Connection.Buffer (H zero path_singleton)
open Mixed (derivs subindices binomial unitIndex)
open Sobolev (axis HasWeakPartial HasL2Partials MultiIndex)
open Sobolev.Multipliers (W LInf derivW derivH productInf derivW_weak derivH_weak productInf_ae)
open Weighted (degree JetIndex X)

section Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The listed derivatives of a bounded class with a smooth representative. -/
theorem classical_multiplier [CompleteSpace V] {n : ℕ} {f : X → V} (hf : ContDiff ℝ ∞ f)
    {u : W n V} (hu : W.value n u =ᵐ[volume] f) {β : MultiIndex 3} (hβ : degree β ≤ n) :
    ⇑(derivW β u) =ᵐ[volume] derivs axis β f := by
  have h₁ : HasWeakPartial ⊤ β f (derivW β u) :=
    (derivW_weak u hβ).congr (ae_restrict_of_ae hu) .rfl
  have hf' : ContDiff ℝ n f := hf.of_le (mod_cast le_top)
  have h₂ := (Sobolev.classical_weak (U := ⊤) hf'.contDiffOn β hβ).1
  rw [← Mixed.derivs_axis] at h₂
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using! h₁.unique h₂

variable [FiniteDimensional ℝ V]

/-- The listed derivatives of a Sobolev class with a smooth representative. -/
theorem classical_sobolev {n : ℕ} {f : X → V} (hf : ContDiff ℝ ∞ f)
    {u : H n V} (hu : H.value n u =ᵐ[volume] f) {β : MultiIndex 3} (hβ : degree β ≤ n) :
    ⇑(derivH β u) =ᵐ[volume] derivs axis β f := by
  letI := FiniteDimensional.complete ℝ V
  have h₁ : HasWeakPartial ⊤ β f (derivH β u) :=
    (derivH_weak u hβ).congr (ae_restrict_of_ae hu) .rfl
  have hf' : ContDiff ℝ n f := hf.of_le (mod_cast le_top)
  have h₂ := (Sobolev.classical_weak (U := ⊤) hf'.contDiffOn β hβ).1
  rw [← Mixed.derivs_axis] at h₂
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using! h₁.unique h₂

theorem jet_class {n : ℕ} (u : H n V) {α : MultiIndex 3} (hα : degree α ≤ n) :
    jet (H.value n u) α =ᵐ[volume] ⇑(derivH α u) := by
  letI := FiniteDimensional.complete ℝ V
  have h := Weighted.derivative_unique (derivH_weak u hα)
  rwa [Weighted.vol_top] at h

end Classical

section Energy

variable {a b c d : ℝ} {k : ℕ∞} {q : ℝ → Elliptic.Field Mat}

/-- Solutions of a path of coercive equations with a path of functionals. -/
theorem energy_path (hq : ∀ t ∈ Icc a b, Bounds (q t) c d) {C : ℝ → Coeff}
    (hC : Connection.Buffer.Path a b k C)
    (he : ∀ t ∈ Icc a b, ⇑(C t) =ᵐ[volume] fun x => euclideanOperator (q t x))
    {L : ℝ → Dual} (hL : Connection.Buffer.Path a b k L) {w : ℝ → Energy}
    (hw : ∀ t ∈ Icc a b, operator (C t) (w t) = L t) : Connection.Buffer.Path a b k w := by
  by_cases hab : a = b
  · subst hab
    exact path_singleton _ _ _
  have hA := path_linear (Y := Coeff) (Z := Energy →L[ℝ] Dual) hC operator
  rw [Connection.Buffer.Path, if_neg hab] at hA hL ⊢
  refine Hilbert.solution_path hA (fun t ht => ?_) hL hw
  obtain ⟨S, hS, -⟩ := (hq t ht).isomorphism
  have hc : (hq t ht).coefficient = C t :=
    Lp.ext ((hq t ht).coefficient_ae.trans (he t ht).symm)
  rw [← hc, ← hS]
  exact S.bijective

end Energy

/-- The hypotheses of the lemma, for one order `l` of differentiability in time. -/
structure GradientData (s₀ s₁ a b : ℝ) (m : ℕ) (l : ℕ∞) (q : ℝ → Elliptic.Field Mat)
    (u : ℝ → Energy) (r : ℝ → H m ℝ) (F : ℝ → H (m + 1) Point) : Prop where
  coefficient : MultiplierPath s₀ s₁ l (m + 1) q
  smooth : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (q t)
  symm : ∀ t ∈ Icc s₀ s₁, ∀ x, (q t x).IsSymm
  lower : 0 < a
  order : a ≤ b
  bounds : ∀ t ∈ Icc s₀ s₁, ∀ x (v : Point), a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (q t x) v, v⟫ ∧
    ⟪euclideanOperator (q t x) v, v⟫ ≤ b * ‖v‖ ^ 2
  energy : Connection.Buffer.Path s₀ s₁ l u
  scalar : Connection.Buffer.Path s₀ s₁ l r
  flux : Connection.Buffer.Path s₀ s₁ l F
  equation : ∀ t ∈ Icc s₀ s₁,
    Equation (q t) (u t).gradient (H.value m (r t)) (H.value (m + 1) (F t))

namespace GradientData

variable {s₀ s₁ a b : ℝ} {m : ℕ} {l : ℕ∞} {q : ℝ → Elliptic.Field Mat} {u : ℝ → Energy}
    {r : ℝ → H m ℝ} {F : ℝ → H (m + 1) Point}

theorem coefficients (h : GradientData s₀ s₁ a b m l q u r F) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    Coefficients (q t) a b m where
  smooth := h.smooth t ht
  symm := h.symm t ht
  lower := h.lower
  order := h.order
  bounds := h.bounds t ht
  derivatives := fun β _ hβ => by
    obtain ⟨Q, -, hQ⟩ := h.coefficient
    exact (memLp_congr_ae (classical_multiplier (h.smooth t ht) (hQ t ht) hβ)).mp (Lp.memLp _)

theorem elliptic (h : GradientData s₀ s₁ a b m l q u r F) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    Bounds (q t) a b where
  measurable := (h.smooth t ht).continuous.aestronglyMeasurable
  positive := h.lower
  order := h.order
  symmetric := .of_forall (h.symm t ht)
  lower := .of_forall fun x v => (h.bounds t ht x v).1
  upper := .of_forall fun x => ContinuousLinearMap.opNorm_le_bound _ (h.lower.le.trans h.order)
    (matrix_bound (h.symm t ht x) h.lower h.order (h.bounds t ht x))

/-- The operator classes of the coefficients form a path in `L^∞`. -/
theorem coefficient_path (h : GradientData s₀ s₁ a b m l q u r F) : ∃ C : ℝ → Coeff,
    Connection.Buffer.Path s₀ s₁ l C ∧
      ∀ t ∈ Icc s₀ s₁, ⇑(C t) =ᵐ[volume] fun x => euclideanOperator (q t x) := by
  obtain ⟨Q, hQ, he⟩ := h.coefficient
  refine ⟨fun t => (matrixAction 3).compLpL ⊤ volume (W.value (m + 1) (Q t)),
    path_linear hQ (((matrixAction 3).compLpL ⊤ volume).comp (W.value (m + 1))), fun t ht => ?_⟩
  filter_upwards [(matrixAction 3).coeFn_compLp (W.value (m + 1) (Q t)), he t ht] with x h₁ h₂
  rw [← h₂]
  exact h₁

/-- The derivatives of the coefficients form paths in `L^∞`. -/
theorem coefficient_derivs (h : GradientData s₀ s₁ a b m l q u r F) {β : MultiIndex 3}
    (hβ : degree β ≤ m + 1) : LebesguePath ⊤ s₀ s₁ l fun t => derivs axis β (q t) := by
  obtain ⟨Q, hQ, hq⟩ := h.coefficient
  exact ⟨fun t => derivW β (Q t), path_linear hQ _, fun t ht =>
    classical_multiplier (h.smooth t ht) (hq t ht) hβ⟩

/-- The derivatives of a path in a Sobolev space form paths in `L²`. -/
theorem jet_path {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} {f : ℝ → H n V} (hf : Connection.Buffer.Path s₀ s₁ l f) {α : MultiIndex 3}
    (hα : degree α ≤ n) : LebesguePath 2 s₀ s₁ l fun t => jet (H.value n (f t)) α :=
  ⟨fun t => derivH α (f t), path_linear hf _, fun t _ => (jet_class (f t) hα).symm⟩

/-- The scalar source along a coordinate direction. -/
theorem scalar_term (h : GradientData s₀ s₁ a b m l q u r F) {γ : MultiIndex 3}
    (hγ : degree γ ≤ m) (k : Fin 3) :
    LebesguePath 2 s₀ s₁ l fun t => along k (jet (H.value m (r t)) γ) :=
  (jet_path h.scalar hγ).linear (ContinuousLinearMap.toSpanSingleton ℝ (axis k) : ℝ →L[ℝ] Point)

/-- The action of one derivative of the coefficients. -/
theorem product_term (h : GradientData s₀ s₁ a b m l q u r F) {β : MultiIndex 3}
    (hβ : degree β ≤ m + 1) {D : ℝ → Elliptic.Field Point} (hD : LebesguePath 2 s₀ s₁ l D) :
    LebesguePath 2 s₀ s₁ l fun t => act (derivs axis β (q t)) (D t) := by
  obtain ⟨A, hA, ha⟩ := h.coefficient_derivs hβ
  obtain ⟨G, hG, hg⟩ := hD
  refine ⟨fun t => productInf (matrixAction 3) (A t) (G t), path_bilinear _ hA hG,
    fun t ht => ?_⟩
  filter_upwards [productInf_ae (matrixAction 3) (A t) (G t), ha t ht, hg t ht] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

theorem correction_term (h : GradientData s₀ s₁ a b m l q u r F) {j : ℕ} (hj : j ≤ m)
    (hG : ∀ η, degree η ≤ j → LebesguePath 2 s₀ s₁ l fun t => jet (u t).gradient η)
    {α : MultiIndex 3} (hα : degree α = j + 1) :
    LebesguePath 2 s₀ s₁ l fun t => correction (q t) (jet (u t).gradient) α := by
  have h₃ := LebesguePath.sum ((subindices α).erase 0)
    (f := fun β t x => (binomial α β : ℝ) •
      act (derivs axis β (q t)) (jet (u t).gradient (α - β)) x) fun β hβ => by
    have hb : degree β ≤ m + 1 :=
      (Connection.Buffer.left_degree (Finset.mem_erase.mp hβ).2).trans
        (hα.le.trans (Nat.succ_le_succ hj))
    exact (h.product_term hb (hG _ (Elliptic.GradientEstimates.lower_degree hα hβ))).linear
      ((binomial α β : ℝ) • ContinuousLinearMap.id ℝ Point)
  refine h₃.congr fun t _ => .of_forall fun x => ?_
  rw [correction, Finset.sum_apply]
  rfl

/-- The source class of the differentiated equation. -/
theorem source_path (h : GradientData s₀ s₁ a b m l q u r F) {j : ℕ} (hj : j ≤ m)
    (hG : ∀ η, degree η ≤ j → LebesguePath 2 s₀ s₁ l fun t => jet (u t).gradient η)
    {α : MultiIndex 3} (hα : degree α = j + 1) {k : Fin 3} (hk : 0 < α k) :
    LebesguePath 2 s₀ s₁ l
      fun t => P (q t) (u t) (H.value m (r t)) (H.value (m + 1) (F t)) α k := by
  have hd : degree (α - unitIndex k) ≤ m := by
    have he : α = (α - unitIndex k) + unitIndex k := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, unitIndex, Pi.single_apply]
      split_ifs with hi
      · subst i; omega
      · simp
    rw [he, Weighted.degree_step] at hα
    omega
  exact ((h.scalar_term hd k).add (jet_path h.flux (hα.le.trans (Nat.succ_le_succ hj)))).add
    (h.correction_term hj hG hα)

/-- One more derivative of the gradient. -/
theorem order_step (h : GradientData s₀ s₁ a b m l q u r F) {j : ℕ} (hj : j ≤ m)
    (hG : ∀ η, degree η ≤ j → LebesguePath 2 s₀ s₁ l fun t => jet (u t).gradient η)
    {α : MultiIndex 3} (hα : degree α = j + 1) :
    LebesguePath 2 s₀ s₁ l fun t => jet (u t).gradient α := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < α k := by
    by_contra! hn
    have : degree α = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hn i)
    omega
  obtain ⟨S, hS, hs⟩ := h.source_path hj hG hα hk
  obtain ⟨C, hC, hc⟩ := h.coefficient_path
  have hw (t : ℝ) (ht : t ∈ Icc s₀ s₁) : ∃ w : Energy,
      jet (u t).gradient α =ᵐ[volume] w.gradient ∧
        Identity (q t) (u t) (H.value m (r t)) (H.value (m + 1) (F t)) α k := by
    obtain ⟨-, -, hd⟩ := Elliptic.GradientEstimates.gradient_estimates (h.coefficients ht)
      (h.equation t ht) ((H.exists_iff m _).mp ⟨r t, rfl⟩) ((H.exists_iff (m + 1) _).mp ⟨F t, rfl⟩)
    obtain ⟨w, -, hw, hi⟩ := hd α (by omega) (by omega)
    exact ⟨w, hw, hi k hk⟩
  choose! w hw using hw
  have hL := path_linear (Y := L2Field Point) (Z := Dual) hS (-gradientPair)
  have hp := energy_path (fun t ht => h.elliptic ht) hC hc hL (w := w) fun t ht => ?_
  · exact ⟨fun t => (w t).gradient, path_linear hp Elliptic.WindowEnergy.gradientL, fun t ht =>
      (hw t ht).1.symm⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have hi := (hw t ht).2.2 v
    rw [Elliptic.WindowEnergy.operator_apply]
    refine (integral_congr_ae ?_).trans (hi.trans ?_)
    · filter_upwards [hc t ht, (hw t ht).1] with x h₁ h₂
      rw [h₁, ← h₂]
      rfl
    · change _ = -(gradientPair (S t) v)
      rw [Elliptic.WindowEnergy.gradientPair_apply, L2.inner_def]
      refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [hs t ht] with x hx
      rw [hx]

/-- All derivatives of the gradient through order `m + 1` are paths in `L²`. -/
theorem order_paths (h : GradientData s₀ s₁ a b m l q u r F) {j : ℕ} (hj : j ≤ m + 1) :
    ∀ η, degree η ≤ j → LebesguePath 2 s₀ s₁ l fun t => jet (u t).gradient η := by
  induction j with
  | zero =>
    intro η hη
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hη)]
    refine ⟨fun t => (u t).gradient, path_linear h.energy Elliptic.WindowEnergy.gradientL,
      fun t _ => ?_⟩
    change _ =ᵐ[volume] Weighted.derivative ⊤ 0 (u t).gradient
    rw [Weighted.derivative_zero]
  | succ j ih =>
    intro η hη
    have ih := ih (by omega)
    rcases Nat.lt_or_eq_of_le hη with hlt | he
    · exact ih η (by omega)
    · exact h.order_step (by omega) ih he

end GradientData

/-- A family with weak derivatives in `L²` whose list of derivatives is a path is a path in the
Sobolev space, by the continuous projection onto the graph. -/
theorem sobolev_of_jets {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {a b : ℝ} {k : ℕ∞} {n : ℕ} {f : ℝ → L2Field V}
    (hf : ∀ t ∈ Icc a b, HasL2Partials n (f t))
    (hj : ∀ α, degree α ≤ n → LebesguePath 2 a b k fun t => jet (f t) α) :
    ∃ G : ℝ → H n V, Connection.Buffer.Path a b k G ∧ ∀ t ∈ Icc a b, H.value n (G t) = f t := by
  letI := FiniteDimensional.complete ℝ V
  choose G hG he using fun α : JetIndex n => hj α.val (Weighted.mem_indices.mp α.property)
  let R : (JetIndex n → L2Field V) →L[ℝ] H n V :=
    ((H.ofFourier n).comp (Connection.Buffer.recover n)).comp
      (PiLp.continuousLinearEquiv 1 ℝ
        (fun _ : JetIndex n => L2Field V)).symm.toContinuousLinearMap
  refine ⟨fun t => R fun α => G α t, path_linear (path_pi hG) R, fun t ht => ?_⟩
  obtain ⟨v, hv⟩ := (H.exists_iff n (f t)).mpr (hf t ht)
  have hR : R (fun α => G α t) = v := by
    have h₁ : (WithLp.toLp 1 (fun α => G α t) : Connection.Buffer.Tuple n (L2Field V)) = v.val := by
      refine PiLp.ext fun α => Lp.ext ((he α t ht).trans ?_)
      have h₂ := jet_class v (Weighted.mem_indices.mp α.property)
      rw [hv] at h₂
      refine h₂.trans (EventuallyEq.of_eq ?_)
      rw [Sobolev.Multipliers.derivH_eq (Weighted.mem_indices.mp α.property)]
      rfl
    change H.ofFourier n (Connection.Buffer.recover n (WithLp.toLp 1 fun α => G α t)) = v
    rw [h₁]
    exact H.ofFourier_fourier v
  change H.value n (R fun α => G α t) = f t
  rw [hR, hv]

/-- **Lemma `st:fd007-1:gradient-continuity`.** The gradient of the energy solution is a path of the
same class in `H^{m+1}`. On a singleton interval this is membership, and at order zero it is
continuity. -/
theorem gradient_continuity {s₀ s₁ a b : ℝ} {m : ℕ} {l : ℕ∞} {q : ℝ → Elliptic.Field Mat}
    {u : ℝ → Energy} {r : ℝ → H m ℝ} {F : ℝ → H (m + 1) Point}
    (h : GradientData s₀ s₁ a b m l q u r F) : ∃ G : ℝ → H (m + 1) Point,
      Connection.Buffer.Path s₀ s₁ l G ∧
        ∀ t ∈ Icc s₀ s₁, H.value (m + 1) (G t) = (u t).gradient :=
  sobolev_of_jets (fun t ht => (Elliptic.GradientEstimates.gradient_estimates (h.coefficients ht)
    (h.equation t ht) ((H.exists_iff m _).mp ⟨r t, rfl⟩)
      ((H.exists_iff (m + 1) _).mp ⟨F t, rfl⟩)).1) (h.order_paths le_rfl)

end Curvature.Coulomb.Window
