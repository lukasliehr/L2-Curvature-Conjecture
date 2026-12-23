import Curvature.Coulomb.Canonical.Estimate
import Curvature.Coulomb.Restart.WindowFamily

/-!
# The initial threshold and the singleton window of a coordinate datum

For Corollary `st:coulomb:initial`. The constant `C_E` of the canonical lemma is fixed once. The
threshold is `η₀ = min {1/2, 1/C_E, γ₀/C_E}` with `γ₀ = γ₀(C_{S,i},1)` and
`C_{S,i} = (4/√3) 4^{3/2}`. For a coordinate datum with `η ≤ η₀` and the memberships of every order
the metric and the columns `E = g^{-1/2}` form a singleton window with the constants `(C_{S,i},1)`,
and its connection has the size `‖Γ‖ ≤ C_E η ≤ γ₀`. The logarithm `Φ_{C_S,K}(g,E)` is written as a
function of the metric and the frame, so the initial frame `f₀ = E exp Φ` depends only on `g`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open CoordinateDensity (matrix form metric_on)
open Harmonic (X volumeMeasure ricciSize)
open Sobolev (axis classicalGradient)
open Window (BoundedPath SobolevPath boundedPath_const sobolevPath_const)
open Canonical (AllBounded AllSobolev columns canonical_columns)

local notation "I" => 𝓘(ℝ, X)

/-! ### The logarithm as a function of the metric and the frame -/

/-- The logarithm `Φ_{C_S,K}(g,E)` of Definition `st:x3-043:leaf-logarithm`, as a function of the
metric and the frame of a singleton window. -/
def leafMap (C_S K : ℝ) (g : BilinearField I X) (E : Fin 3 → X → X) : SkewX :=
  chosenClass fun φ => ∃ (C_A : ℝ) (D : WindowData 0 0 C_S K C_A),
    D.metric 0 = g ∧ D.frame 0 = E ∧ φ = D.leafLogarithm 0

/-- On every leaf of every window `Φ_{C_S,K}(g(t),E(t))` is the logarithm of the leaf. -/
theorem leafMap_eq {a b t C_S K C_A : ℝ} (D : WindowData a b C_S K C_A) (ht : t ∈ Icc a b) :
    leafMap C_S K (D.metric t) (D.frame t) = D.leafLogarithm t := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 0 := left_mem_Icc.mpr le_rfl
  let V := (D.restrict ht).constant (le_refl (0:ℝ))
  obtain ⟨C, W, hg, hE, h⟩ := chosenClass_spec (P := fun φ => ∃ (C : ℝ)
    (W : WindowData 0 0 C_S K C), W.metric 0 = D.metric t ∧ W.frame 0 = D.frame t ∧
      φ = W.leafLogarithm 0) ⟨V.leafLogarithm 0, C_A, V, rfl, rfl, rfl⟩
  exact h.trans (WindowData.leafLogarithm_leaf h₀ ht hg hE)

namespace InitialFrame

/-! ### The constants -/

/-- The Sobolev constant `C_{S,i} = (4/√3) 4^{3/2}` of the initial leaf. -/
def sobolevConstant : ℝ := 4 / √3 * 4 ^ (3/2:ℝ)

theorem one_le_sobolevConstant : 1 ≤ sobolevConstant := by
  have h₁ : √3 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h₂ : (1:ℝ) ≤ 4 / √3 := by rwa [one_le_div (by positivity)]
  exact one_le_mul_of_one_le_of_one_le h₂ (Real.one_le_rpow (by norm_num) (by norm_num))

/-- The absolute constant `C_E` of the canonical lemma. -/
def canonicalConstant : ℝ := canonical_columns.choose

/-- The constant of the exhaustion (E) in the canonical lemma. -/
def exhaustionConstant : ℝ := canonical_columns.choose_spec.choose

theorem one_le_canonicalConstant : 1 ≤ canonicalConstant :=
  canonical_columns.choose_spec.choose_spec.1

theorem one_le_exhaustionConstant : 1 ≤ exhaustionConstant :=
  canonical_columns.choose_spec.choose_spec.2.1

/-- The threshold `η₀ = min {1/2, 1/C_E, γ₀/C_E}` of Corollary `st:coulomb:initial`, with
`γ₀ = γ₀(C_{S,i},1)` of Definition `st:x3-043:gauge-constants`. -/
def threshold : ℝ := min (1/2) (min (1 / canonicalConstant)
  (windowThreshold sobolevConstant 1 / canonicalConstant))

theorem threshold_pos : 0 < threshold := by
  have h := zero_lt_one.trans_le one_le_canonicalConstant
  exact lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (windowThreshold_pos one_le_sobolevConstant) h))

theorem threshold_le_half : threshold ≤ 1/2 := min_le_left _ _

theorem canonical_threshold : canonicalConstant * threshold ≤ 1 := by
  have h := zero_lt_one.trans_le one_le_canonicalConstant
  rw [mul_comm, ← le_div_iff₀ h]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem window_threshold : canonicalConstant * threshold ≤ windowThreshold sobolevConstant 1 := by
  have h := zero_lt_one.trans_le one_le_canonicalConstant
  rw [mul_comm, ← le_div_iff₀ h]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-! ### The class of data -/

variable {g : BilinearField I X} {k : Field X ℝ 2}

/-- A coordinate datum with `η ≤ η₀`, `g, g⁻¹ ∈ C_b^m` and `Dg ∈ H^m(dx)` for every `m`. -/
structure SmallDatum (g : BilinearField I X) (k : Field X ℝ 2) : Prop where
  datum : Datum g k
  small : eta g k ≤ ENNReal.ofReal threshold
  bounded : AllBounded (matrix g)
  inverse : AllBounded fun x => (matrix g x)⁻¹
  sobolev : AllSobolev (classicalGradient (matrix g))

/-- The components of a one-form with array in every `H^m`. -/
theorem allSobolev_components {F : Field X Mat₃ 1} (h : AllSobolev (slotArray F)) :
    AllSobolev (components F) := fun m => by
  have h₁ : SobolevPath 0 0 ⊤ m fun _ x =>
      (WithLp.toLp 2 fun j => F x (tupleAxis fun _ => j) : Elliptic.Form Mat₃) :=
    SobolevPath.pi (V := Mat₃) (f := fun _ x j => F x (tupleAxis fun _ => j)) fun j =>
      SobolevPath.entry (V := Mat₃) (sobolevPath_const (k := ⊤) (h m) 0 0) fun _ => j
  obtain ⟨G, -, hG⟩ := h₁
  refine ⟨G 0, (hG 0 ⟨le_rfl, le_rfl⟩).trans (.of_eq (funext fun x => ?_))⟩
  exact PiLp.ext fun j => (components_axis F x j).symm

namespace SmallDatum

variable (h : SmallDatum g k)
include h

theorem riemannian : IsRiemannian I g := h.datum.riemannian

theorem eta_le_half : eta g k ≤ 1/2 := by
  refine (h.small.trans (ENNReal.ofReal_le_ofReal threshold_le_half)).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The conclusions of the canonical lemma with the fixed constants. -/
theorem canonical :
    let E := columns g
    let Γ := rotational h.riemannian.toSmoothMetric E
    ((∀ x, (frameArray fun j => E j x).PosDef ∧
        (frameArray fun j => E j x) ^ 2 = (matrix g x)⁻¹) ∧
      Frame g E ∧ (∀ j, ContDiff ℝ ∞ (E j)) ∧
      AllBounded (fun x => frameArray fun j => E j x) ∧
      AllSobolev (classicalGradient fun x => frameArray fun j => E j x) ∧
      AllSobolev (slotArray Γ)) ∧
    (IsH1 h.riemannian Γ (cov h.riemannian.toSmoothMetric Γ) ∧
      ricciSize h.riemannian univ +
          ENNReal.ofReal (normH1 h.riemannian Γ (cov h.riemannian.toSmoothMetric Γ)) +
          eLpNorm (classicalGradient (matrix g)) 3 volume +
          eLpNorm (classicalGradient fun x => frameArray fun j => E j x) 2 volume +
          eLpNorm (classicalGradient fun x => frameArray fun j => E j x) 6 volume ≤
        ENNReal.ofReal canonicalConstant * eta g k) ∧
    IsSlice h.riemannian ∧ IsSobolev h.riemannian sobolevConstant ∧
      IsExhausted h.riemannian exhaustionConstant :=
  canonical_columns.choose_spec.choose_spec.2.2 g k h.datum h.eta_le_half h.bounded h.inverse
    h.sobolev

theorem band (x : X) : matrix g x ∈ Canonical.band :=
  Canonical.matrix_band h.riemannian ((Canonical.size_parts h.riemannian).1.trans h.eta_le_half) x

theorem comparable : MetricWeights.Comparable g 4 := Canonical.comparable_of_band h.band

theorem ricci_le : IsRicci h.riemannian 1 := by
  have h₁ := (((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans
    h.canonical.2.1.2
  refine h₁.trans ((mul_le_mul_right h.small _).trans ?_)
  rw [← ENNReal.ofReal_mul (zero_le_one.trans one_le_canonicalConstant)]
  exact ENNReal.ofReal_le_ofReal canonical_threshold

/-- The metric and the canonical columns as a singleton window with `(C_S,K) = (C_{S,i},1)`. -/
def window : WindowData 0 0 sobolevConstant 1 exhaustionConstant :=
  have hs := h.canonical.1
  let V : FrameFamily 0 0 :=
    { n := fun _ => 1
      h := fun z => form g z.2
      E := fun j z => columns g j z.2
      le := le_rfl
      smooth_h := familySmooth_singleton.mpr
        (contDiffOn_univ.mp (metric_on h.riemannian).smooth)
      smooth_E := fun j => familySmooth_singleton.mpr (hs.2.2.1 j)
      symm := fun _ _ x => h.riemannian.symm x
      pos := fun _ _ x => h.riemannian.positive x
      ortho := fun _ _ x i j => hs.2.1.orthonormal x i j
      smooth_n := fun h => absurd h (lt_irrefl _)
      lapse := fun h => absurd h (lt_irrefl _) }
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 0) : V.connection t =
      rotational h.riemannian.toSmoothMetric (columns g) := V.connection_eq ht
  { V with
    one_le_S := one_le_sobolevConstant
    one_le_K := le_rfl
    one_le_A := one_le_exhaustionConstant
    comparable := ⟨4, by norm_num, fun _ _ => h.comparable⟩
    sobolev := fun _ _ => h.canonical.2.2.2.1
    ricci := fun _ _ => h.ricci_le
    exhausted := fun _ _ => h.canonical.2.2.2.2
    bounded_metric := fun r => boundedPath_const (h.bounded r) 0 0
    bounded_inverse := fun r => boundedPath_const (h.inverse r) 0 0
    bounded_lapse := fun h => absurd h (lt_irrefl _)
    bounded_reciprocal := fun h => absurd h (lt_irrefl _)
    gradient_path := fun m => sobolevPath_const (h.sobolev m) 0 0
    connection_path := fun m =>
      (sobolevPath_const (allSobolev_components hs.2.2.2.2.2 m) 0 0).congr fun t ht =>
        congrArg components (hc t ht) }

theorem window_metric (t : ℝ) : h.window.metric t = g := rfl

theorem window_frame (t : ℝ) : h.window.frame t = columns g := rfl

omit h in
theorem zero_mem : (0:ℝ) ∈ Icc (0:ℝ) 0 := left_mem_Icc.mpr le_rfl

theorem window_connection : h.window.connection 0 =
    rotational h.riemannian.toSmoothMetric (columns g) := h.window.connection_eq zero_mem

/-- The size of the connection is at most `C_E η`. -/
theorem connection_le :
    h.window.connectionNorm zero_mem ≤ canonicalConstant * (eta g k).toReal := by
  have hC := zero_le_one.trans one_le_canonicalConstant
  have h₁ := ((((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans
    h.canonical.2.1.2)
  have ht := h.datum.eta_lt_top
  rw [← ENNReal.ofReal_toReal ht.ne, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)] at h₁
  rw [WindowData.connectionNorm, h.window_connection]
  exact h₁

theorem eta_le : (eta g k).toReal ≤ threshold := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.small
  rwa [ENNReal.toReal_ofReal threshold_pos.le] at this

/-- The size `C_E η` is at most `γ₀(C_{S,i},1)`. -/
theorem size_window : canonicalConstant * (eta g k).toReal ≤ windowThreshold sobolevConstant 1 :=
  (mul_le_mul_of_nonneg_left h.eta_le (zero_le_one.trans one_le_canonicalConstant)).trans
    window_threshold

/-- The size `C_E η` is at most `η₁(C_{S,i},1)`. -/
theorem size_gauge : canonicalConstant * (eta g k).toReal ≤ gaugeThreshold sobolevConstant 1 :=
  h.size_window.trans windowThreshold_le

theorem connection_gauge :
    h.window.connectionNorm zero_mem ≤ gaugeThreshold sobolevConstant 1 :=
  h.connection_le.trans h.size_gauge

end SmallDatum
end InitialFrame
end Curvature.Coulomb
