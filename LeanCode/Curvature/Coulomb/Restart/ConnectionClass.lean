import Curvature.Coulomb.Restart.FixedPoint
import Curvature.Coulomb.Window.PathProducts

/-!
# The external connection of a window as a class

For Theorem `st:coulomb-restart:theorem` and Lemma `st:fd043-1:window-implicit`. The external
connection `Γ(t)` of a window has skew values. Its components form a smooth path in every `Hᵐ`
with values in `𝔰𝔬(3)`. The class of `Γ(t)` in `H¹_ext(g(t);𝔰𝔬(3))` has the norm
`‖Γ(t)‖₂ + ‖∇Γ(t)‖₂` of the smooth one-form.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Connection (Buffer.Path)
open Connection.Buffer (H)
open Window (SobolevPath graphEquiv graphEquiv_value path_linear)

local notation "I" => 𝓘(ℝ, X)

/-- A path of functions in `H¹` is a path of classes. -/
theorem class_path {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {a b : ℝ} {k : ℕ∞} {f : ℝ → X → W} (h : SobolevPath a b k 1 f) :
    ∃ G : ℝ → H1 ℝ W, Buffer.Path a b k G ∧ ∀ t ∈ Icc a b, (G t).value =ᵐ[volume] f t := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨fun t => graphEquiv W (F t), path_linear hF (graphEquiv W : H 1 W →L[ℝ] H1 ℝ W), he⟩

/-- The components with values in `𝔰𝔬(3)`. -/
def skewComponents (F : Field X Mat₃ 1) (x : X) : Form Skew₃ :=
  formMap Skew₃.orthogonalProjectionOnto (components F x)

theorem skewComponents_apply (F : Field X Mat₃ 1) (x : X) (j : Fin 3) :
    skewComponents F x j = Skew₃.orthogonalProjectionOnto (components F x j) := rfl

theorem fieldOne_skewComponents (F : Field X Mat₃ 1) : fieldOne (skewComponents F) =
    skewValues F := by
  funext x
  refine field_ext fun K => ?_
  rw [fieldOne_axis, skewComponents_apply]
  change _ = Skew₃.orthogonalProjectionOnto (F x (tupleAxis K))
  refine congrArg _ ?_
  change entry (OpenPartialHomeomorph.refl X) F (fun _ => K 0) x = _
  rw [entry_refl]
  exact congrArg (fun J : Fin 1 → Fin 3 => F x (tupleAxis J))
    (funext fun i => congrArg K (Subsingleton.elim 0 i))

namespace WindowData

variable {a b C_S K C_A t : ℝ} (D : WindowData a b C_S K C_A)

theorem connection_mem (ht : t ∈ Icc a b) (x : X) (w : Fin 1 → TangentSpace I x) :
    D.connection t x w ∈ Skew₃ := by
  rw [D.connection_eq ht]
  exact rotational_skew (D.riemannian ht) (D.isFrame ht) x w

theorem connection_smooth (ht : t ∈ Icc a b) : Smooth (D.connection t) := by
  rw [D.connection_eq ht]
  exact rotational_smooth (D.riemannian ht) (D.isFrame ht)

theorem skewComponents_coe (ht : t ∈ Icc a b) (x : X) (j : Fin 3) :
    (skewComponents (D.connection t) x j : Mat₃) = components (D.connection t) x j :=
  congrArg Subtype.val (Skew₃.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨components (D.connection t) x j, D.connection_mem ht _ _⟩)

theorem skew_path (m : ℕ) : SobolevPath a b ⊤ m fun t => skewComponents (D.connection t) :=
  (D.connection_path m).linear (formMap Skew₃.orthogonalProjectionOnto)

/-- The classes `Γ(t)` in `H¹(dx;𝔰𝔬(3)³)`. -/
def connectionClass : ℝ → SkewH := (class_path (D.skew_path 1)).choose

theorem connectionClass_path : Buffer.Path a b ⊤ D.connectionClass :=
  (class_path (D.skew_path 1)).choose_spec.1

theorem connectionClass_value (ht : t ∈ Icc a b) :
    (D.connectionClass t).value =ᵐ[volume] skewComponents (D.connection t) :=
  (class_path (D.skew_path 1)).choose_spec.2 t ht

theorem connectionClass_ae (ht : t ∈ Icc a b) :
    ∀ᵐ x, ∀ j, ((D.connectionClass t).value x j : Mat₃) = components (D.connection t) x j := by
  filter_upwards [D.connectionClass_value ht] with x hx j
  rw [hx]
  exact D.skewComponents_coe ht x j

theorem connectionClass_field (ht : t ∈ Icc a b) :
    ∀ᵐ x, skewValues (D.connection t) x = fieldOne (D.connectionClass t).value x := by
  have h := fieldOne_congr (D.connectionClass_value ht)
  rw [fieldOne_skewComponents] at h
  exact h.mono fun _ hx => hx.symm

theorem connection_isH1 (ht : t ∈ Icc a b) : IsH1 (D.riemannian ht) (skewValues (D.connection t))
    (skewValues (cov (D.riemannian ht).toSmoothMetric (D.connection t))) := by
  obtain ⟨G, hG⟩ := ((D.leaf ht).isH1_iff (skewValues (D.connection t))).mpr
    ⟨D.connectionClass t, D.connectionClass_field ht⟩
  have hs := D.connection_smooth ht
  have hw : WeakCov (D.metric t) (skewValues (D.connection t))
      (skewValues (cov (D.riemannian ht).toSmoothMetric (D.connection t))) := by
    have h := (hs.mapValues Skew₃.orthogonalProjectionOnto).weak (D.riemannian ht).toSmoothMetric
    rwa [cov_mapValues _ hs] at h
  exact ⟨hG.value, hG.derivative.congr (hG.weak.unique (D.riemannian ht) hw), hw⟩

/-- The norm of the class is `‖Γ‖₂ + ‖∇Γ‖₂` for the smooth external connection. -/
theorem connectionClass_size (ht : t ∈ Icc a b) :
    ((D.leaf ht).normH Skew₃).size (D.connectionClass t) =
      size (D.riemannian ht) 2 (D.connection t) +
        size (D.riemannian ht) 2 (cov (D.riemannian ht).toSmoothMetric (D.connection t)) := by
  have h := ((D.leaf ht).isH1_fields (D.connection_isH1 ht) (D.connectionClass_field ht)).2
  refine h.symm.trans ?_
  have h₁ := length_skewValues (D.riemannian ht) (D.connection_mem ht)
  have h₂ := length_skewValues (D.riemannian ht) (U := cov (D.riemannian ht).toSmoothMetric
    (D.connection t)) (cov_mem _ Skew₃ (D.connection_smooth ht) (D.connection_mem ht))
  exact congrArg₂ (· + ·)
    (congrArg (fun l => (eLpNorm l 2 (volumeMeasure (D.riemannian ht))).toReal) h₁)
    (congrArg (fun l => (eLpNorm l 2 (volumeMeasure (D.riemannian ht))).toReal) h₂)

end WindowData
end Curvature.Coulomb
