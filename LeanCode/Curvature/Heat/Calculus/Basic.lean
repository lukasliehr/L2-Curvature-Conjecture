import Curvature.Heat.OperatorBackground

/-!
# Continuous functions of a positive contraction

Part 5, `st:heat-a:calculus` (1)–(3). The map on the interval is
mathlib's `cfcHomSuperset`, the composition of `cfcHom` with restriction
to the real spectrum. Norm estimates also hold for the zero Hilbert space.
-/

open Filter Set
open scoped ComplexOrder InnerProductSpace Topology

noncomputable section

namespace Curvature.Heat

/-- The coordinate symbol on the common interval. -/
def coord : C(Y, ℝ) := (ContinuousMap.id ℝ).restrict Y

@[simp] theorem coord_apply (r : Y) : coord r = (r : ℝ) := rfl

namespace IsPositiveContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)

include hR in
theorem spectrum_subset : spectrum ℝ R ⊆ Y := by
  intro r hr
  exact ⟨nonnegative_spectrum hR.selfAdjoint hR.nonneg hr,
    (le_abs_self r).trans ((spectrum_abs_le hr).trans hR.norm_le)⟩

/-- Restriction of symbols to the real spectrum, as a real star homomorphism. -/
def restrict : C(Y, ℝ) →⋆ₐ[ℝ] C(spectrum ℝ R, ℝ) :=
  ContinuousMap.compStarAlgHom' ℝ ℝ ⟨_, continuous_id.subtype_map hR.spectrum_subset⟩

theorem restrict_apply (f : C(Y, ℝ)) (r : spectrum ℝ R) :
    hR.restrict f r = f ⟨r.val, hR.spectrum_subset r.property⟩ := rfl

/-- The unital real star homomorphism into complex-linear operators. -/
def calculus : C(Y, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  cfcHomSuperset hR.selfAdjoint hR.spectrum_subset

theorem calculus_apply (f : C(Y, ℝ)) :
    hR.calculus f = cfcHom hR.selfAdjoint (hR.restrict f) := rfl

@[simp] theorem calculus_coord : hR.calculus coord = R :=
  cfcHomSuperset_id hR.selfAdjoint hR.spectrum_subset

theorem calculus_selfAdjoint (f : C(Y, ℝ)) : IsSelfAdjoint (hR.calculus f) :=
  cfcHom_predicate hR.selfAdjoint (hR.restrict f)

theorem norm_calculus_eq (f : C(Y, ℝ)) : ‖hR.calculus f‖ = ‖hR.restrict f‖ :=
  norm_cfcHom R (hR.restrict f) hR.selfAdjoint

theorem norm_calculus_le (f : C(Y, ℝ)) : ‖hR.calculus f‖ ≤ ‖f‖ := by
  rw [hR.norm_calculus_eq]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun r =>
    f.norm_coe_le_norm ⟨r.val, hR.spectrum_subset r.property⟩

include hR in
/-- The constant one restricts to zero on the empty spectrum. -/
theorem one_eq_zero_of_spectrum_empty (he : spectrum ℝ R = ∅) :
    (1 : H →L[ℂ] H) = 0 := by
  have h : hR.restrict 1 = hR.restrict 0 := by
    ext r
    exact False.elim (he.subset r.property)
  have h' : hR.calculus 1 = hR.calculus 0 := congrArg (cfcHom (R := ℝ) hR.selfAdjoint) h
  simpa only [map_one, map_zero] using h'

/-- The identities and the estimate in `sc:heat:bounded-calculus`. -/
theorem bounded_calculus (f g : C(Y, ℝ)) (c : ℝ) :
    hR.calculus 1 = 1 ∧ hR.calculus coord = R ∧
    hR.calculus (f + c • g) = hR.calculus f + c • hR.calculus g ∧
    hR.calculus (f * g) = hR.calculus f * hR.calculus g ∧
    hR.calculus f = star (hR.calculus f) ∧
    ‖hR.calculus f‖ ≤ (⨆ r, |f r|) ∧
    hR.calculus f * hR.calculus g = hR.calculus g * hR.calculus f := by
  refine ⟨map_one _, hR.calculus_coord, by rw [map_add, map_smul], map_mul _ _ _,
    (hR.calculus_selfAdjoint f).star_eq.symm, ?_, ?_⟩
  · simpa only [ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs] using hR.norm_calculus_le f
  · rw [← map_mul, ← map_mul, mul_comm f g]

/-- Pull a square through the calculus using the adjoint on one factor. -/
theorem inner_calculus_sq (f : C(Y, ℝ)) (x : H) :
    ⟪x, hR.calculus (f * f) x⟫_ℂ = (↑(‖hR.calculus f x‖ ^ 2) : ℂ) := by
  rw [map_mul]
  change ⟪x, hR.calculus f (hR.calculus f x)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, (hR.calculus_selfAdjoint f).adjoint_eq,
    Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

theorem inner_calculus_nonneg {f : C(Y, ℝ)} (hf : 0 ≤ f) (x : H) :
    0 ≤ ⟪x, hR.calculus f x⟫_ℂ := by
  let g : C(Y, ℝ) := ⟨fun r => √(f r), Real.continuous_sqrt.comp f.continuous⟩
  have h : g * g = f := by
    ext r
    exact Real.mul_self_sqrt (hf r)
  rw [← h, hR.inner_calculus_sq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

theorem inner_calculus_mono {f g : C(Y, ℝ)} (h : f ≤ g) (x : H) :
    ⟪x, hR.calculus f x⟫_ℂ ≤ ⟪x, hR.calculus g x⟫_ℂ := by
  have hp := hR.inner_calculus_nonneg (sub_nonneg.mpr h) x
  rwa [map_sub, sub_apply, inner_sub_right, sub_nonneg] at hp

/-- The upper bound uses the supremum of the signed symbol. -/
theorem inner_calculus_le (f : C(Y, ℝ)) (x : H) :
    ⟪x, hR.calculus f x⟫_ℂ ≤ (↑((⨆ r, f r) * ‖x‖ ^ 2) : ℂ) := by
  let c : ℝ := ⨆ r, f r
  have hb : BddAbove (range ⇑f) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact f.apply_le_norm r
  have h : f ≤ c • (1 : C(Y, ℝ)) := by
    intro r
    change f r ≤ c * 1
    rw [mul_one]
    exact le_ciSup hb r
  refine (hR.inner_calculus_mono h x).trans_eq ?_
  rw [map_smul, map_one]
  change ⟪x, (c : ℂ) • x⟫_ℂ = _
  rw [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg ((c : ℂ) * ·) (inner_self_eq_norm_sq_to_K _)

/-- The same calculus as a bounded map of real normed spaces. -/
def calculusCLM : C(Y, ℝ) →L[ℝ] (H →L[ℂ] H) where
  toLinearMap := hR.calculus.toAlgHom.toLinearMap
  cont := cfcHomSuperset_continuous hR.selfAdjoint hR.spectrum_subset

@[simp] theorem calculusCLM_apply (f : C(Y, ℝ)) : hR.calculusCLM f = hR.calculus f := rfl

theorem opNorm_calculusCLM_le : ‖hR.calculusCLM‖ ≤ 1 :=
  hR.calculusCLM.opNorm_le_bound zero_le_one fun f => by
    rw [one_mul]
    exact hR.norm_calculus_le f

theorem tendsto_calculus {ι : Type*} {l : Filter ι} {u : ι → C(Y, ℝ)} {f : C(Y, ℝ)}
    (hu : TendstoUniformly (fun i r => u i r) f l) :
    Tendsto (fun i => ‖hR.calculus (u i) - hR.calculus f‖) l (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp <|
    (hR.calculusCLM.continuous.tendsto f).comp
      ((ContinuousMap.tendsto_iff_tendstoUniformly (F := u) (f := f)).mpr hu)

end IsPositiveContraction
end Curvature.Heat
