import Curvature.Aggregation.PrefixHeat.PhaseExterior

/-!
# Exterior operators of an increasing phase

Step 3 of `st:fd147-3:exterior`. The exterior field of an increasing phase over `ℝ³` contains the
hypotheses of `st:lapse:fixed-exterior:bound` in the identity chart on `|x| > R₀`. For a cutoff with
support in `|x| ≥ 2R₁` the operators have the slice and the spacetime estimates, also for a spectral
annulus which is reduced to one radius.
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
open Optical Optical.AngularGeometry
open Optical.Buffer (coefMatrix)
open Optical.Lapse.FixedExterior
open Optical.PhaseSlab (flatVolume planeBasis size sliceVolume)
open Optical.SlabCalculus (box)
open Sobolev (MultiIndex axis)

namespace PhaseExterior

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    (P : SpherePhase D) (R₀ : ℝ)

/-- The phase satisfies the hypotheses on the phase in the exterior lemma. -/
theorem phase_end : ExteriorPhase D (normalEnd R₀) P.u R₀ where
  chart := normalEnd_atlas _
  range := rfl
  smooth := (jointOn_of_param (J := Time.Domain.closedInterval hS)
    (Optical.Slab.product_iff.mpr fun χ hχ ψ hψ t ht x hx θ hθ =>
      P.smooth χ hχ ψ hψ t ht x hx θ ⟨hθ,mem_univ θ⟩)).mono fun _ h => ⟨h.1,mem_univ _⟩
  equation q hq _ θ := P.equation q hq θ (mem_univ θ)
  positive q hq _ θ := P.positive q hq θ (mem_univ θ)

private theorem end_differential (x : Space) :
    mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd R₀).symm x = ContinuousLinearMap.id ℝ Space :=
  mfderiv_id

theorem end_metric (x : ℝ × Space) : D.spatialIn (normalEnd R₀) x = D.slice x := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change D.h x.1 x.2 (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd R₀).symm x.2 v)
    (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd R₀).symm x.2 w) = _
  rw [end_differential]
  rfl

/-- The components of the exterior lemma are the components of `N` in the frame `e_i`. -/
theorem end_component (x : ℝ × Space) (θ : Sphere) (i : Fin 3) :
    normalComponent D (normalEnd R₀) P.u i x θ = normalList P x θ i := by
  change D.h x.1 x.2 _ (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (normalEnd R₀).symm x.2
    (Initial.Continuity.frame (coefMatrix (D.spatialIn (normalEnd R₀) x)) i)) = _
  rw [end_differential,end_metric]
  rfl

variable {R₀} {t : ℝ}

/-- The remainder and the component list are smooth on the exterior at every time. -/
theorem end_smooth (ht : t ∈ Icc 0 S) : JointOn (outside R₀) (remainderField P t) ∧
    JointOn (outside R₀) fun z => normalList P (t,z.1) z.2 := by
  have hs : ContDiffOn ℝ ∞ (fun y : Space => (t,y)) (outside R₀) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hm : MapsTo (fun y : Space => (t,y)) (outside R₀)
    (Optical.SlabCalculus.region (Time.Domain.closedInterval hS) (normalEnd R₀)) :=
      fun _ hy => ⟨ht,hy⟩
  refine ⟨(phase_end P R₀).remainder_joint.base hs hm,?_⟩
  have h1 (i : Fin 3) : JointOn (outside R₀) fun z => normalList P (t,z.1) z.2 i :=
    (((phase_end P R₀).component_joint i).base hs hm).congr fun y _ θ =>
      (end_component P R₀ (t,y) θ i).symm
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

variable {P} {η K : ℝ} {E : ℤ → ℝ}

/-- The exterior field contains the hypotheses of the exterior lemma if `|b - 1| ≤ κ/2`. -/
theorem bounds (h : PhaseExterior P R₀ η K E)
    (hb : ∀ t ∈ Icc 0 S, ∀ x θ, |P.b (t,x) θ - 1| ≤ ratio / 2) :
    ExteriorBounds D (normalEnd R₀) P.u K R₀ E where
  defect_le t ht x _ θ := hb t ht x θ
  phase_le t ht γ _ hγ j x hx hj θ := by
    have h1 := h.phase_le t ht γ 0 hγ (by norm_num) (by omega) j x hx hj θ (planeBasis θ)
    rwa [length_spatial (outside_open _) (end_smooth P ht).1 hx] at h1
  angular_le t ht γ _ hγ j x hx hj θ :=
    (derivs_angularD_le (outside_open _) (end_smooth P ht).1 hx (planeBasis θ) γ).trans
      (h.phase_le t ht γ 1 hγ (by norm_num) (by omega) j x hx hj θ (planeBasis θ))
  wave_le t ht γ hγ j x hx hj θ := h.wave_space t ht γ hγ j x hx hj θ
  metric_le t ht x hx i k := by
    have h1 := (h.metric_le t ht 0 (by simp) x hx).1
    rw [Mixed.derivs_zero] at h1
    rw [end_metric]
    exact (matrix_entry _ i k).trans h1
  defect_derivs t ht γ _ hγ x hx θ := (h.lapse_space t ht γ hγ x hx θ).2
  normal_derivs t ht γ hγ x hx θ i := by
    have hs := (end_smooth P (R₀ := R₀) ht).2.at_angle θ
    have h1 : derivs axis γ (fun y => normalComponent D (normalEnd R₀) P.u i
        (t,(normalEnd R₀).symm y) θ) x = derivs axis γ (fun y => normalList P (t,y) θ) x i := by
      have h2 : (fun y => normalComponent D (normalEnd R₀) P.u i (t,(normalEnd R₀).symm y) θ) =
          fun y => EuclideanSpace.proj (𝕜 := ℝ) i (normalList P (t,y) θ) :=
        funext fun y => end_component P R₀ (t,y) θ i
      rw [h2,derivs_word]
      exact words_map (outside_open _) (hs.of_le (m := ((Mixed.word γ).map axis).length)
        (by exact_mod_cast le_top)) (EuclideanSpace.proj (𝕜 := ℝ) i) le_rfl hx
    rw [h1]
    exact (PiLp.norm_apply_le _ i).trans (h.normal_space t ht γ hγ x hx θ)

/-- The exterior operators for `qcβ^mN^{⊗r}`, `r ∈ {0,1}`, with a Borel input `h ∈ L²(dξ)` which is
supported in `0 < s₀ ≤ |ξ| ≤ s₁`. The case `s₀ = s₁` is included. One integral is used at all times
of `[0,S]`. It converges absolutely, is Borel and vanishes for `|x| < 2R₁`. -/
theorem operators (h : PhaseExterior P R₀ η K E)
    (hb : ∀ t ∈ Icc 0 S, ∀ x θ, |P.b (t,x) θ - 1| ≤ ratio / 2) (hS₁ : S ≤ 1) {R₁ B η₀ CE : ℝ}
    (W : ExteriorWitness K R₀ R₁ B η₀ CE) (h0 : 0 < η) (hη : η ≤ min ratio η₀) {q : Space → ℂ}
    (hq : ExteriorCutoff (normalEnd R₀) B R₁ q) (m : ℕ) {r : ℕ} (hr : r ≤ 1) {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) {f : Space → ℂ} (hf : Measurable f)
    (hsupp : ∀ ξ, f ξ ≠ 0 → s₀ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ s₁) (h2 : MemLp f 2 volume) :
    let U := operator D P.u q m r f
    (∀ x : ℝ × Space, x.1 ∈ Icc 0 S →
      Integrable (integrand (fun θ => P.u (x.1,x.2,θ)) (symbol D P.u q m r x) f)) ∧
    BorelSection (Time.Domain.closedInterval hS) U ∧
    (∀ x : ℝ × Space, ‖x.2‖ < 2 * R₁ → U x = 0) ∧
    (∀ t ∈ Icc 0 S, eLpNorm (fun x => size D (t,x) (U (t,x))) 2 (sliceVolume D t) ≤
      ENNReal.ofReal (CE * η * ratio^m) * eLpNorm f 2 volume) ∧
    eLpNorm (fun x => size D x (U x)) 2 (flatVolume D) ≤
      ENNReal.ofReal (CE * η * ratio^m) * eLpNorm f 2 volume := by
  have d : AnnulusDatum s₀ (s₁+1) f := ⟨hs₀,by linarith,hf,fun ξ hξ =>
    ⟨(hsupp ξ hξ).1,(hsupp ξ hξ).2.trans (by linarith)⟩,h2⟩
  have hs' := fun x hx => (hq.support x hx).1
  obtain ⟨h3,h4⟩ := W.bound hS hS₁ (phase_end P R₀) h0 hη h.envelope (h.bounds hb) hq m hr d
  refine ⟨fun x hx => (phase_end P R₀).converges hs' d m r hx,
    (phase_end P R₀).operator_borel hs' hq.smooth.continuous d m r,
    fun x hx => operator_zero ?_,h3,h4⟩
  by_contra hn
  exact absurd (hq.support _ hn).2 (not_le.mpr hx)

end PhaseExterior

end Curvature.Aggregation
