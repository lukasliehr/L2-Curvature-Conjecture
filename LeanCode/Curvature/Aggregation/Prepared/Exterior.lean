import Curvature.Aggregation.Prepared.Choices
import Curvature.Aggregation.Prepared.FirstJets
import Curvature.Aggregation.SignedPrefix.FaceFrame

/-!
# Face and exterior estimates of a prepared prefix

Definition `st:angular:faces`, field (2). The face input is the one of `st:fm136-4:face-input` at
`K_f`. On `|x| > R₀` the remainder `ρ = u - t - x·ω`, the wave coefficient, the metric matrices, the
lapse and the components of `N` in the frame `e_i = ∑_j (g_t^{-1/2})_{ji}∂_j` satisfy the exterior
bounds at `K_e` with a dyadic sequence of square sum at most `K_e²η²`. These bounds are hypotheses
of Lemma `st:lapse:fixed-exterior:bound`, so for `η ≤ η_ext` the exterior operators with the cutoff
`1 - χ₀` have the two estimates with the fixed constant `C_E`.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix.Norms.Frobenius Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Exterior.RoundJets (length)
open Initial.CapArea (Frame)
open Mixed (derivs)
open Optical.AngularGeometry
open Optical.Buffer (coefMatrix)
open Optical.Lapse.FixedExterior
open Optical.PhaseSlab (flatVolume size sliceVolume)
open Sobolev (MultiIndex axis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-! ### The exterior fields -/

/-- The remainder `ρ_ext(t,x,ω) = u(t,x,ω) - t - x·ω` of the chosen phase in the normal labels. -/
def phaseRemainder (t : ℝ) (z : Space × Sphere) : ℝ :=
  X.phase.u (t,z.1,z.2) - t - ⟪z.1,(z.2 : Space)⟫_ℝ

/-- The list of the components `g_t(N,e_i)` in the frame `e_i = ∑_j (g_t^{-1/2})_{ji}∂_{x_j}`. -/
def normalList (x : ℝ × Space) (θ : Sphere) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => X.datum.slab.slice x (X.N x θ)
    (Initial.Continuity.frame (coefMatrix (X.datum.slab.slice x)) i)

/-- On `|x| > R₀` the phase is `u = t + x·ω + ρ_ext`. -/
theorem phase_expansion (t : ℝ) (x : Space) (θ : Sphere) :
    X.phase.u (t,x,θ) = t + ⟪x,(θ : Space)⟫_ℝ + X.phaseRemainder t (x,θ) := by
  rw [phaseRemainder]
  ring

/-- The exterior bounds of field (2) at the constant `K` for the dyadic sequence `E`. All bounds are
uniform for `t ∈ [0,S]`, for the angle and, with `D = 2^j`, on the shells `D ≤ |x| < 2D` in
`|x| > R₀`. Spatial derivatives have a multi-index `γ`. Round covariant derivatives of order `d` are
taken at fixed `(t,x)` and have the square sum over a round orthonormal frame in every slot. The
matrices and the component lists have Euclidean square sums. -/
structure ExteriorField (K : ℝ) (E : ℤ → ℝ) : Prop where
  /-- `E_D ≥ 0` for `D ≥ R₀/2` and `∑_D E_D² ≤ K²η²`. -/
  envelope : Envelope C.R₀ (K * η) E
  /-- `|∂_x^γ∇_ω^dρ| ≤ KD^{-1/2-|γ|}E_D` for `|γ|, d ≤ 5` and `|γ| + d ≤ 6`. -/
  phase_le : ∀ t ∈ Icc 0 S, ∀ (γ : MultiIndex 3) (d : ℕ), ∑ i, γ i ≤ 5 → d ≤ 5 →
    ∑ i, γ i + d ≤ 6 → ∀ j : ℤ, ∀ x ∈ outside C.R₀, x ∈ shell j → ∀ (θ : Sphere) (b : Frame θ),
      length b (Exterior.RoundJets.mixed (X.phaseRemainder t) γ d x θ) ≤
        K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  /-- `|∂_x^γc| ≤ KD^{-3/2-|γ|}E_D` for `|γ| ≤ 4`. -/
  wave_space : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ j : ℤ, ∀ x ∈ outside C.R₀,
    x ∈ shell j → ∀ θ, |derivs axis γ (fun y => X.wave (t,y) θ) x| ≤
      K * ((2:ℝ)^j)^(-(3/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  /-- `|∇_ω^dc| ≤ KD^{-3/2}E_D` for `d ≤ 4`. -/
  wave_angle : ∀ t ∈ Icc 0 S, ∀ d : ℕ, d ≤ 4 → ∀ j : ℤ, ∀ x ∈ outside C.R₀, x ∈ shell j →
    ∀ (θ : Sphere) (b : Frame θ),
      length b (Exterior.RoundJets.mixed (fun z => X.wave (t,z.1) z.2) 0 d x θ) ≤
        K * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j
  /-- `g_t`, `g_t⁻¹` and their spatial derivatives through order four are bounded by `K`. -/
  metric_le : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside C.R₀,
    ‖derivs axis γ (fun y => coefMatrix (X.datum.slab.slice (t,y))) x‖ ≤ K ∧
      ‖derivs axis γ (fun y => (coefMatrix (X.datum.slab.slice (t,y)))⁻¹) x‖ ≤ K
  /-- The spatial derivatives of `b`, `b - 1` and of the components of `N`. -/
  lapse_space : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside C.R₀, ∀ θ,
    |derivs axis γ (fun y => X.b (t,y) θ) x| ≤ K ∧
      |derivs axis γ (fun y => X.b (t,y) θ - 1) x| ≤ K
  normal_space : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside C.R₀, ∀ θ,
    ‖derivs axis γ (fun y => X.normalList (t,y) θ) x‖ ≤ K
  /-- The round derivatives of `b`, `b - 1` and of the components of `N`. -/
  lapse_angle : ∀ t ∈ Icc 0 S, ∀ d : ℕ, d ≤ 4 → ∀ x ∈ outside C.R₀, ∀ (θ : Sphere) (b : Frame θ),
    length b (Exterior.RoundJets.mixed (fun z => X.b (t,z.1) z.2) 0 d x θ) ≤ K ∧
      length b (Exterior.RoundJets.mixed (fun z => X.b (t,z.1) z.2 - 1) 0 d x θ) ≤ K
  normal_angle : ∀ t ∈ Icc 0 S, ∀ d : ℕ, d ≤ 4 → ∀ x ∈ outside C.R₀, ∀ (θ : Sphere) (b : Frame θ),
    length b (Exterior.RoundJets.mixed (fun z => X.normalList (t,z.1) z.2) 0 d x θ) ≤ K

/-! ### The hypotheses of the exterior lemma -/

/-- The chosen phase satisfies the hypotheses on the phase in the exterior lemma. -/
theorem exteriorEnd : ExteriorPhase X.datum.slab (normalEnd C.R₀) X.phase.u C.R₀ where
  chart := normalEnd_atlas _
  range := rfl
  smooth := (jointOn_of_param (J := X.time) (Optical.Slab.product_iff.mpr
    fun χ hχ ψ hψ t ht x hx θ hθ => X.phase.smooth χ hχ ψ hψ t ht x hx θ
      ⟨hθ,mem_univ θ⟩)).mono fun _ h => ⟨h.1,mem_univ _⟩
  equation q hq _ θ := X.phase.equation q hq θ (mem_univ θ)
  positive q hq _ θ := X.phase.positive q hq θ (mem_univ θ)

private theorem end_differential (x : Space) :
    mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd C.R₀).symm x = ContinuousLinearMap.id ℝ Space :=
  mfderiv_id

/-- In the exterior chart the slice metric is the metric in the normal labels. -/
theorem end_metric (x : ℝ × Space) :
    X.datum.slab.spatialIn (normalEnd C.R₀) x = X.datum.slab.slice x := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change X.datum.slab.h x.1 x.2 (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd C.R₀).symm x.2 v)
    (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd C.R₀).symm x.2 w) = _
  rw [end_differential]
  rfl

/-- The fields of the exterior lemma are the fields of the prefix. -/
theorem exterior_fields (x : ℝ × Space) (θ : Sphere) :
    opticalLapse X.datum.slab X.phase.u x θ = X.b x θ ∧
      Optical.SlabCalculus.box X.datum.slab (atAngle X.phase.u θ) x = X.wave x θ ∧
      remainder (normalEnd C.R₀) X.phase.u x θ = X.phaseRemainder x.1 (x.2,θ) ∧
      ∀ i, normalComponent X.datum.slab (normalEnd C.R₀) X.phase.u i x θ =
        X.normalList x θ i := by
  refine ⟨rfl,rfl,rfl,fun i => ?_⟩
  change X.datum.slab.h x.1 x.2 _ (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd C.R₀).symm x.2
    (Initial.Continuity.frame (coefMatrix (X.datum.slab.spatialIn (normalEnd C.R₀) x)) i)) = _
  rw [end_differential,X.end_metric]
  rfl

variable {X} {K : ℝ} {E : ℤ → ℝ} {t : ℝ}

private theorem time_maps (ht : t ∈ Icc 0 S) :
    MapsTo (fun y : Space => (t,y)) (outside C.R₀)
      (Optical.SlabCalculus.region X.time (normalEnd C.R₀)) := fun _ hy => ⟨ht,hy⟩

/-- The remainder and the component list are smooth on the exterior at every time. -/
theorem exterior_smooth (ht : t ∈ Icc 0 S) : JointOn (outside C.R₀) (X.phaseRemainder t) ∧
    JointOn (outside C.R₀) fun z => X.normalList (t,z.1) z.2 := by
  have hs : ContDiffOn ℝ ∞ (fun y : Space => (t,y)) (outside C.R₀) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  refine ⟨X.exteriorEnd.remainder_joint.base hs (time_maps (X := X) ht),?_⟩
  have h1 (i : Fin 3) : JointOn (outside C.R₀) fun z => X.normalList (t,z.1) z.2 i :=
    ((X.exteriorEnd.component_joint i).base hs (time_maps (X := X) ht)).congr fun y _ θ =>
      ((X.exterior_fields (t,y) θ).2.2.2 i).symm
  exact jointOn_iff.mpr (contDiffOn_euclidean.mpr fun i => jointOn_iff.mp (h1 i))

private theorem matrix_entry (G : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) : |G i k| ≤ ‖G‖ := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  refine Real.abs_le_sqrt ?_
  have h1 : G i k ^ 2 = ‖G i k‖ ^ (2:ℝ) := by
    rw [Real.norm_eq_abs,Real.rpow_two,sq_abs]
  rw [h1]
  exact (Finset.single_le_sum (f := fun k => ‖G i k‖ ^ (2:ℝ)) (fun _ _ => by positivity)
    (Finset.mem_univ k)).trans (Finset.single_le_sum
      (f := fun i => ∑ k, ‖G i k‖ ^ (2:ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i))

/-- The exterior bounds of field (2) contain the hypotheses of the exterior lemma. -/
theorem ExteriorField.bounds (h : X.ExteriorField K E) :
    ExteriorBounds X.datum.slab (normalEnd C.R₀) X.phase.u K C.R₀ E where
  defect_le t ht x _ θ := (X.near (t,x) ht θ).trans_eq (by norm_num [ratio])
  phase_le t ht γ _ hγ j x hx hj θ := by
    have h1 := h.phase_le t ht γ 0 hγ (by norm_num) (by omega) j x hx hj θ (X.charts.basis θ)
    rwa [length_spatial (outside_open _) (exterior_smooth ht).1 hx] at h1
  angular_le t ht γ _ hγ j x hx hj θ :=
    (derivs_angularD_le (outside_open _) (exterior_smooth ht).1 hx (X.charts.basis θ) γ).trans
      (h.phase_le t ht γ 1 hγ (by norm_num) (by omega) j x hx hj θ (X.charts.basis θ))
  wave_le t ht γ hγ j x hx hj θ := h.wave_space t ht γ hγ j x hx hj θ
  metric_le t ht x hx i k := by
    have h1 := (h.metric_le t ht 0 (by simp) x hx).1
    rw [Mixed.derivs_zero] at h1
    rw [X.end_metric]
    exact (matrix_entry _ i k).trans h1
  defect_derivs t ht γ _ hγ x hx θ := (h.lapse_space t ht γ hγ x hx θ).2
  normal_derivs t ht γ hγ x hx θ i := by
    have hs := (exterior_smooth (X := X) ht).2.at_angle θ
    have h1 : derivs axis γ (fun y => normalComponent X.datum.slab (normalEnd C.R₀) X.phase.u i
        (t,(normalEnd C.R₀).symm y) θ) x =
          derivs axis γ (fun y => X.normalList (t,y) θ) x i := by
      have h2 : (fun y => normalComponent X.datum.slab (normalEnd C.R₀) X.phase.u i
          (t,(normalEnd C.R₀).symm y) θ) =
            fun y => EuclideanSpace.proj (𝕜 := ℝ) i (X.normalList (t,y) θ) :=
        funext fun y => (X.exterior_fields (t,y) θ).2.2.2 i
      rw [h2,derivs_word]
      exact words_map (outside_open _) (hs.of_le (m := ((Mixed.word γ).map axis).length)
        (by exact_mod_cast le_top)) (EuclideanSpace.proj (𝕜 := ℝ) i) le_rfl hx
    rw [h1]
    exact (PiLp.norm_apply_le _ i).trans (h.normal_space t ht γ hγ x hx θ)

end SignedPrefix
end Curvature.Aggregation
