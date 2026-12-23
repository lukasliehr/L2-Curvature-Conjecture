import Curvature.Coulomb.Restart.WindowImplicit
import Curvature.Coulomb.Restart.Gauge

/-!
# The normalized leaf logarithm

Definition `st:x3-043:leaf-logarithm`, first part. On a leaf with metric `g`, frame `E` and
external connection `Γ` of norm at most `η₁(C_S,K)` the logarithm `Φ(g,E)` is the unique fixed point
of `v ↦ -R_g(Γ + B_Γ(v))` in the closed ball of radius `r₁(C_S,K)` of `X_g(𝔰𝔬(3))`. It depends only
on `C_S`, `K`, `g` and `E`. Its continuous representative is smooth and its gradient lies in every
`Hᵐ`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form)
open Sobolev (classicalGradient)
open Connection.Buffer (H)

local notation "I" => 𝓘(ℝ, X)

section Metric

variable {g g' : BilinearField I X}

theorem size_metric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    (h : g = g') (hg : IsRiemannian I g) (hg' : IsRiemannian I g') (p : ℝ≥0∞) (U : Field X V i) :
    size hg p U = size hg' p U := by
  subst h
  rfl

theorem divergence_metric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : g = g') (hg : IsRiemannian I g) (hg' : IsRiemannian I g') (F : Field X V 1)
    (w : Tests X V) : divergence hg F w = divergence hg' F w := by
  subst h
  rfl

theorem rotational_metric (h : g = g') (hg : IsRiemannian I g) (hg' : IsRiemannian I g')
    (E : Fin 3 → TangentField X X) :
    rotational hg.toSmoothMetric E = rotational hg'.toSmoothMetric E := by
  subst h
  rfl

theorem normH1_metric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (h : g = g')
    (hg : IsRiemannian I g) (hg' : IsRiemannian I g') (F : Field X V 1) :
    normH1 hg F (cov hg.toSmoothMetric F) = normH1 hg' F (cov hg'.toSmoothMetric F) := by
  subst h
  rfl

end Metric

namespace CoordinateLeaf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S S' : CoordinateLeaf}

/-- The covariant derivative of a class depends only on the metric of the leaf. -/
theorem covL_metric (h : S.g = S'.g) (F : H1 ℝ (Form V)) : S.covL V F = S'.covL V F := by
  refine Lp.ext ((S.covL_ae F).trans (.trans (.of_eq ?_) (S'.covL_ae F).symm))
  funext x
  rw [CoordinateLeaf.connection, CoordinateLeaf.connection, h]

/-- The norm of `X_g(V)` depends only on the metric of the leaf. -/
theorem normX_metric (h : S.g = S'.g) (v : Elliptic.X ℝ V) :
    (S.normX V).size v = (S'.normX V).size v := by
  rw [S.normX_size, S'.normX_size, covL_metric h]
  exact congrArg₂ (· + ·) (size_metric h _ _ _ _) (size_metric h _ _ _ _)

end CoordinateLeaf

/-- A member of a predicate on `X(𝔰𝔬(3))`, and zero if there is none. -/
def chosenClass (P : SkewX → Prop) : SkewX :=
  open Classical in if h : ∃ φ, P φ then h.choose else 0

theorem chosenClass_spec {P : SkewX → Prop} (h : ∃ φ, P φ) : P (chosenClass P) := by
  rw [chosenClass, dif_pos h]
  exact h.choose_spec

namespace RegularLeaf

variable {C_S K : ℝ}

/-- `v` is a fixed point of `v ↦ -R_g(Γ + B_Γ(v))` in the closed ball of radius `r₁`. -/
def IsLogarithm (S : RegularLeaf C_S K) (Γ : SkewH) (φ : SkewX) : Prop :=
  (S.normX Skew₃).size φ ≤ gaugeRadius C_S K ∧ φ = -(S.inverse Skew₃ (Γ + skewRemainder Γ φ))

/-- The fixed point in the closed ball of radius `r₁`, for a connection class `Γ`. -/
def logarithm (S : RegularLeaf C_S K) (Γ : SkewH) : SkewX := chosenClass (S.IsLogarithm Γ)

theorem logarithm_spec (S : RegularLeaf C_S K) (hC : 1 ≤ C_S) {Γ : SkewH}
    (h : (S.normH Skew₃).size Γ ≤ gaugeThreshold C_S K) :
    S.IsLogarithm Γ (S.logarithm Γ) ∧ ∀ ψ, S.IsLogarithm Γ ψ → ψ = S.logarithm Γ := by
  have h₁ := (S.coulomb_gauge hC h le_rfl).1
  have h₂ : S.IsLogarithm Γ (S.logarithm Γ) := chosenClass_spec h₁.exists
  exact ⟨h₂, fun ψ hψ => h₁.unique hψ h₂⟩

theorem isLogarithm_metric {S S' : RegularLeaf C_S K} (h : S.g = S'.g) (Γ : SkewH) :
    S.IsLogarithm Γ = S'.IsLogarithm Γ := by
  funext φ
  refine propext (and_congr ?_ ?_)
  · rw [CoordinateLeaf.normX_metric h φ]
  · refine (S.gaugeMap_iff Γ φ).trans (Iff.trans ?_ (S'.gaugeMap_iff Γ φ).symm)
    exact forall_congr' fun w => by rw [divergence_metric h S.riem S'.riem]

theorem logarithm_metric {S S' : RegularLeaf C_S K} (h : S.g = S'.g) (Γ : SkewH) :
    S.logarithm Γ = S'.logarithm Γ := congrArg chosenClass (isLogarithm_metric h Γ)

end RegularLeaf

namespace WindowData

variable {a b C_S K C_A t : ℝ} (D : WindowData a b C_S K C_A)

/-- The norm `‖Γ(t)‖₂ + ‖∇Γ(t)‖₂` of the external rotational connection of a leaf. -/
def connectionNorm (ht : t ∈ Icc a b) : ℝ :=
  normH1 (D.riemannian ht) (D.connection t)
    (cov (D.riemannian ht).toSmoothMetric (D.connection t))

/-- Definition `st:x3-043:leaf-logarithm`. The logarithm `Φ(g(t),E(t))` on the leaf at the time
`t`. -/
def leafLogarithm (t : ℝ) : SkewX :=
  open Classical in
    if ht : t ∈ Icc a b then (D.regularLeaf ht).logarithm (D.connectionClass t) else 0

theorem leafLogarithm_eq (ht : t ∈ Icc a b) :
    D.leafLogarithm t = (D.regularLeaf ht).logarithm (D.connectionClass t) := dif_pos ht

theorem leafLogarithm_spec (ht : t ∈ Icc a b) (h : D.connectionNorm ht ≤ gaugeThreshold C_S K) :
    (D.regularLeaf ht).IsLogarithm (D.connectionClass t) (D.leafLogarithm t) ∧
      ∀ ψ, (D.regularLeaf ht).IsLogarithm (D.connectionClass t) ψ → ψ = D.leafLogarithm t := by
  rw [D.leafLogarithm_eq ht]
  exact (D.regularLeaf ht).logarithm_spec D.one_le_S ((D.connectionClass_size ht).trans_le h)

section Congruence

variable {D} {a' b' C_A' t' : ℝ} {D' : WindowData a' b' C_S K C_A'} (ht : t ∈ Icc a b)
    (ht' : t' ∈ Icc a' b') (hg : D.metric t = D'.metric t') (hE : D.frame t = D'.frame t')
include ht ht' hg hE

theorem connection_leaf : D.connection t = D'.connection t' := by
  rw [D.connection_eq ht, D'.connection_eq ht', hE]
  exact rotational_metric hg (D.riemannian ht) (D'.riemannian ht') _

theorem connectionNorm_leaf : D.connectionNorm ht = D'.connectionNorm ht' := by
  rw [connectionNorm, connectionNorm, connection_leaf ht ht' hg hE]
  exact normH1_metric hg (D.riemannian ht) (D'.riemannian ht') _

theorem connectionClass_leaf : D.connectionClass t = D'.connectionClass t' := by
  refine form_ext ?_
  filter_upwards [D.connectionClass_value ht, D'.connectionClass_value ht'] with x h₁ h₂
  rw [h₁, h₂, connection_leaf ht ht' hg hE]

/-- The logarithm depends only on `C_S`, `K`, the metric and the frame of the leaf. -/
theorem leafLogarithm_leaf : D.leafLogarithm t = D'.leafLogarithm t' := by
  rw [D.leafLogarithm_eq ht, D'.leafLogarithm_eq ht', connectionClass_leaf ht ht' hg hE]
  exact RegularLeaf.logarithm_metric hg _

end Congruence

/-- If the connection is small on every leaf, then the logarithms are a family of fixed points as
in Lemma `st:fd043-1:window-implicit` with `r = r₁`. -/
theorem isFixedFamily_logarithm
    (h : ∀ t (ht : t ∈ Icc a b), D.connectionNorm ht ≤ gaugeThreshold C_S K) :
    D.IsFixedFamily D.leafLogarithm (gaugeRadius C_S K) where
  fixed t ht := (D.leafLogarithm_spec ht (h t ht)).1.2
  size_lt t ht := by
    have h₁ := (D.leafLogarithm_spec ht (h t ht)).1
    exact ((D.coulomb_gauge ht (h t ht) le_rfl).2.2.1 _ h₁.1 h₁.2).size_le.2.2
  lipschitz t ht := (D.coulomb_gauge ht (h t ht) le_rfl).2.2.2.2

/-- The continuous representative of the logarithm is smooth and its gradient lies in every
`Hᵐ`. -/
theorem leafLogarithm_regular (ht : t ∈ Icc a b)
    (h : D.connectionNorm ht ≤ gaugeThreshold C_S K) :
    ContDiff ℝ ∞ (D.leafLogarithm t).representative ∧
      ∀ m, ∃ G : H m (Form Skew₃),
        H.value m G =ᵐ[volume] classicalGradient (D.leafLogarithm t).representative := by
  have h₀ : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  have h₁ (s : ℝ) (hs : s ∈ Icc t t) :
      (D.restrict ht).connectionNorm hs ≤ gaugeThreshold C_S K := by
    obtain rfl : s = t := le_antisymm hs.2 hs.1
    exact (connectionNorm_leaf (D := D.restrict ht) (D' := D) hs ht rfl rfl).trans_le h
  have h₂ := (window_implicit ((D.restrict ht).isFixedFamily_logarithm h₁)).2.2.1 t h₀
  rw [leafLogarithm_leaf (D := D) (D' := D.restrict ht) ht h₀ rfl rfl]
  exact ⟨h₂.1, h₂.2.2⟩

end WindowData
end Curvature.Coulomb
