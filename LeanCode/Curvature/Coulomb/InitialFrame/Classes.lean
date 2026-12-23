import Curvature.Coulomb.InitialFrame.Window

/-!
# The normalized logarithm of the initial leaf and its classes

For Corollary `st:coulomb:initial`. A smooth one-form with values in `𝔰𝔬(3)` that represents a class
in `H¹` has its classical covariant derivative as weak derivative and the norm of the class. The
same holds for a smooth representative of a function in `X`. Hence the bound
`‖A‖ + ‖φ‖ ≤ C₁ C_E η` of the gauge theorem is one for the classical connection of the frame
`f₀ = E exp φ` and for the classical derivatives of `φ`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open CoordinateDensity (matrix)
open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Sobolev (axis classicalGradient)
open Window (BoundedPath SobolevPath bounded_slices boundedPath_singleton sobolevPath_singleton)
open Canonical (AllBounded AllSobolev columns)

local notation "I" => 𝓘(ℝ, X)

/-! ### Classical representatives -/

/-- A smooth skew one-form that represents a class in `H¹` has the norm of this class. -/
theorem CoordinateLeaf.smooth_class (S : CoordinateLeaf) {F : Field X Mat₃ 1} (hF : Smooth F)
    (hs : ∀ x v, F x v ∈ Skew₃) {A : SkewH}
    (hA : ∀ᵐ x, ∀ j, (A.value x j : Mat₃) = F x (tupleAxis fun _ => j)) :
    IsH1 S.riem F (cov S.riem.toSmoothMetric F) ∧
      normH1 S.riem F (cov S.riem.toSmoothMetric F) = (S.normH Skew₃).size A := by
  have h₁ : skewComponents F =ᵐ[volume] A.value := by
    filter_upwards [hA] with x hx
    refine PiLp.ext fun j => Subtype.ext (Eq.trans ?_ (hx j).symm)
    rw [skewComponents_apply, components_axis]
    exact congrArg Subtype.val (Skew₃.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨F x (tupleAxis fun _ => j), hs x _⟩)
  have h₂ : ∀ᵐ x, skewValues F x = fieldOne A.value x := by
    have h := fieldOne_congr h₁
    rwa [fieldOne_skewComponents] at h
  obtain ⟨G, hG⟩ := (S.isH1_iff (skewValues F)).mpr ⟨A, h₂⟩
  have hw : WeakCov S.g (skewValues F) (skewValues (cov S.riem.toSmoothMetric F)) := by
    have h := (hF.mapValues Skew₃.orthogonalProjectionOnto).weak S.riem.toSmoothMetric
    rwa [cov_mapValues _ hF] at h
  have hk : IsH1 S.riem (skewValues F) (skewValues (cov S.riem.toSmoothMetric F)) :=
    ⟨hG.value, hG.derivative.congr (hG.weak.unique S.riem hw), hw⟩
  have hc := cov_mem S.riem.toSmoothMetric Skew₃ hF hs
  constructor
  · exact Eq.mp (congrArg₂ (fun U W => IsH1 S.riem U W) (mapValues_projection Skew₃ hs)
      (mapValues_projection Skew₃ hc)) (hk.mapValues Skew₃.subtypeL)
  · refine Eq.trans ?_ (S.isH1_fields hk h₂).2
    exact (congrArg₂ (· + ·)
      (congrArg (fun l => (eLpNorm l 2 (volumeMeasure S.riem)).toReal)
        (length_skewValues S.riem hs))
      (congrArg (fun l => (eLpNorm l 2 (volumeMeasure S.riem)).toReal)
        (length_skewValues S.riem hc))).symm

/-- The smooth representative of a function in `X` has its classical derivatives as weak ones. -/
theorem CoordinateLeaf.smooth_potential (S : CoordinateLeaf) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {φ : Elliptic.X ℝ V}
    (h : ContDiff ℝ ∞ φ.representative) :
    IsX S.riem φ.representative (differential φ.representative)
        (cov S.riem.toSmoothMetric (differential φ.representative)) ∧
      Coulomb.normX S.riem (differential φ.representative)
        (cov S.riem.toSmoothMetric (differential φ.representative)) = (S.normX V).size φ := by
  letI := FiniteDimensional.complete ℝ V
  have hx := S.isX φ
  have h₀ := φ.representative_ae
  have hs := smooth_function.mpr h.contMDiff
  have hd := differential_eq S.riem.toSmoothMetric h.contMDiff
  have h₁ := hs.weak S.riem.toSmoothMetric
  rw [hd] at h₁
  have hsd : Smooth (differential φ.representative) := hd ▸ hs.derivative S.riem.toSmoothMetric
  have hv : ∀ᵐ x ∂volumeMeasure S.riem,
      function (⇑φ.value) x = function φ.representative x :=
    (ae_density S.riem).mpr (h₀.mono fun x hx => by
      ext w
      exact hx.symm)
  have h₃ := ((S.weak_differential φ).congr S.riem hv (.of_forall fun _ => rfl)).unique S.riem h₁
  have h₄ := (hx.weak_second.congr S.riem h₃ (.of_forall fun _ => rfl)).unique S.riem
    (hsd.weak S.riem.toSmoothMetric)
  have h₅ := (ae_density S.riem).mp h₃
  have h₆ := (ae_density S.riem).mp h₄
  exact ⟨S.isX_congr hx h₀.symm h₅ h₆, S.normX_eq (h₅.mono fun _ h => h.symm)
    (h₆.mono fun _ h => h.symm)⟩

namespace InitialFrame

/-- A bounded smooth function with gradient in every `H^m` is in every `C_b^m`. -/
theorem allBounded_of_gradient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : X → V} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hD : AllSobolev (classicalGradient f)) : AllBounded f := fun r => by
  have h : BoundedPath (0:ℝ) 0 ⊤ r fun _ => f := by
    refine bounded_slices le_rfl (fun _ _ => hf) (boundedPath_singleton.mpr
      ⟨hf.of_le (by simp), fun α => ⟨C, fun x => ?_⟩⟩) (fun q => sobolevPath_singleton.mpr (hD q)) r
    rw [Weighted.degree_eq_zero.mp (Nat.le_zero.mp (Weighted.mem_indices.mp α.property)),
      Mixed.derivs_zero]
    exact hb x
  obtain ⟨F, -, hF⟩ := h
  exact ⟨F 0, hF 0 (left_mem_Icc.mpr le_rfl)⟩

/-! ### The initial frame as a function of the metric -/

/-- The logarithm `φ = Φ_{C_{S,i},1}(g,E)` with `E = g^{-1/2}`. -/
def logarithm (g : BilinearField I X) : SkewX := leafMap sobolevConstant 1 g (columns g)

/-- The rotation `O = exp φ`. -/
def rotation (g : BilinearField I X) : X → Mat₃ := gaugeRotation (logarithm g)

/-- The initial Coulomb frame `f₀ = EO`. It depends only on the metric. -/
def initialFrame (g : BilinearField I X) : Fin 3 → X → X := rotatedFrame (columns g) (rotation g)

variable {g : BilinearField I X} {k : Field X ℝ 2}

theorem frameArray_initial (x : X) : (frameArray fun j => initialFrame g j x) =
    (frameArray fun j => columns g j x) * rotation g x :=
  frameArray_rotated (columns g) (rotation g) x

namespace SmallDatum

/-- The logarithm on every leaf of every window with this metric and these columns. -/
theorem logarithm_leaf {a b t C_A : ℝ} (D : WindowData a b sobolevConstant 1 C_A)
    (ht : t ∈ Icc a b) (hg : D.metric t = g) (hE : D.frame t = columns g) :
    D.leafLogarithm t = logarithm g := by
  rw [← leafMap_eq D ht, hg, hE, logarithm]

variable (h : SmallDatum g k)
include h

theorem logarithm_eq : h.window.leafLogarithm 0 = logarithm g :=
  logarithm_leaf h.window zero_mem rfl rfl

theorem rotation_eq : h.window.leafRotation 0 = rotation g :=
  congrArg gaugeRotation h.logarithm_eq

theorem frame_eq : h.window.normalizedFrame 0 = initialFrame g :=
  congrArg (rotatedFrame (columns g)) h.rotation_eq

theorem connection_eq : h.window.normalizedConnection zero_mem =
    rotational h.riemannian.toSmoothMetric (initialFrame g) :=
  congrArg (rotational h.riemannian.toSmoothMetric) h.frame_eq

/-- The conclusions of the gauge theorem at `η = C_E η(g,k)`. -/
theorem gauge : IsGauge (h.window.regularLeaf zero_mem) (h.window.connectionClass 0)
    (canonicalConstant * (eta g k).toReal) (logarithm g) := by
  have hl := (h.window.leafLogarithm_spec zero_mem h.connection_gauge).1
  rw [h.logarithm_eq] at hl
  exact (h.window.coulomb_gauge zero_mem h.connection_le h.size_gauge).2.2.1 _ hl.1 hl.2

theorem logarithm_smooth : ContDiff ℝ ∞ (logarithm g).representative := by
  have := (h.window.leafLogarithm_regular zero_mem h.connection_gauge).1
  rwa [h.logarithm_eq] at this

theorem logarithm_sobolev : AllSobolev (classicalGradient (logarithm g).representative) := by
  have := (h.window.leafLogarithm_regular zero_mem h.connection_gauge).2
  rwa [h.logarithm_eq] at this

theorem logarithm_le (x : X) : ‖(logarithm g).representative x‖ ≤ 1 / 60 :=
  (h.gauge.continuous.2.2 x).trans (sup_radius one_le_sobolevConstant)

theorem logarithm_bounded : AllBounded (logarithm g).representative :=
  allBounded_of_gradient h.logarithm_smooth h.logarithm_le h.logarithm_sobolev

theorem rotation_smooth : ContDiff ℝ ∞ (rotation g) := gaugeRotation_smooth h.logarithm_smooth

theorem frame : Frame g (initialFrame g) := by
  have := h.window.normalizedFrame_frame zero_mem h.connection_gauge
  rwa [h.frame_eq] at this

/-- The classical connection of `f₀` in terms of `Γ` and `O`. -/
theorem connection_apply (x : X) (v : Fin 1 → X) :
    rotational h.riemannian.toSmoothMetric (initialFrame g) x v =
      (rotation g x)⁻¹ * rotational h.riemannian.toSmoothMetric (columns g) x v * rotation g x +
        (rotation g x)⁻¹ * fderiv ℝ (rotation g) x (v 0) := by
  have := h.window.normalizedConnection_apply zero_mem h.connection_gauge x v
  rwa [h.connection_eq, h.rotation_eq, h.window_connection] at this

/-- The covariant trace of the connection vanishes. -/
theorem connection_trace (x : X) : traceForm h.riemannian (cov h.riemannian.toSmoothMetric
    (rotational h.riemannian.toSmoothMetric (initialFrame g))) x = 0 := by
  have := h.window.normalizedConnection_trace zero_mem h.connection_gauge x
  rwa [h.connection_eq] at this

/-- The weak divergence of the connection vanishes. -/
theorem connection_divergence (w : Tests X Mat₃) : divergence h.riemannian
    (rotational h.riemannian.toSmoothMetric (initialFrame g)) w = 0 := by
  have := h.window.normalizedConnection_divergence zero_mem h.connection_gauge w
  rwa [h.connection_eq] at this

/-- The equation `∂_i(q^{ij} A_j) = 0` for tests in the coordinates. -/
theorem coordinate_equation :
    CoordinateDivergence g (rotational h.riemannian.toSmoothMetric (initialFrame g)) 0 := by
  have hA := rotational_smooth h.riemannian h.frame
  refine (coordinate_divergence h.riemannian (fun χ hχ J =>
    Weighted.ExteriorCutoff.local_all (hA.entries hχ J) 0) ?_).mp fun w => ?_
  · exact locallyIntegrable_zero
  · rw [h.connection_divergence w]
    simp

/-- The intrinsic norms of the connection and of the logarithm. -/
theorem gauge_sizes :
    let A := rotational h.riemannian.toSmoothMetric (initialFrame g)
    let φ := (logarithm g).representative
    (IsH1 h.riemannian A (cov h.riemannian.toSmoothMetric A) ∧
      IsX h.riemannian φ (differential φ) (cov h.riemannian.toSmoothMetric (differential φ))) ∧
    normH1 h.riemannian A (cov h.riemannian.toSmoothMetric A) +
        normX h.riemannian (differential φ) (cov h.riemannian.toSmoothMetric (differential φ)) ≤
      gaugeConstant sobolevConstant 1 * (canonicalConstant * (eta g k).toReal) := by
  intro A φ
  obtain ⟨A', dO, h₁, h₂, -, h₃⟩ := h.gauge.connection
  have h₄ := weak_classical h.riemannian h.rotation_smooth h₁
  have hc := (h.window.leaf zero_mem).smooth_class (F := A) (A := A')
    (rotational_smooth h.riemannian h.frame) (rotational_skew h.riemannian h.frame) (by
      filter_upwards [h₂, h₄, h.window.connectionClass_ae zero_mem] with x h₅ h₆ h₇ j
      refine (h₅ j).trans (Eq.trans ?_ (h.connection_apply x _).symm)
      rw [h₇ j, components_axis, h₆ j, h.window_connection]
      rfl)
  have hp := (h.window.leaf zero_mem).smooth_potential h.logarithm_smooth
  refine ⟨⟨hc.1, hp.1⟩, ?_⟩
  exact (congrArg₂ (· + ·) hc.2 hp.2).trans_le h₃

/-- The rotation tends to the identity at infinity. -/
theorem rotation_infinity : Tendsto (rotation g) (cocompact X) (𝓝 1) := h.gauge.infinity

end SmallDatum
end InitialFrame
end Curvature.Coulomb
