import Curvature.Geometry.Current.Geometry

/-!
# Tangent connection identities up to the boundary

The normal-frame commutator is the usual bundle curvature because the bracket
of any two of the normal frame fields vanishes at the point. In addition, the
induced covariant differential of a map on the tangent bundle acts fibrewise.
-/

open Filter Module Set IsManifold Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Current

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {X Y : ∀ q : M, TangentSpace I q} {p : M}

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
theorem entry_eq_pullback (Y : ∀ q : M, TangentSpace I q) (p : M) :
    EqOn (vectorEntry I p Y)
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm Y (range I)) (extChartAt I p).target := by
  intro z hz
  have he := ContinuousLinearMap.inverse_eq
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz)
  rw [mpullbackWithin_apply, he]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem normal_bracket (hg : SmoothMetric I g)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0) :
    mlieBracket I X Y p = 0 := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  let χ := extChartAt I p
  have ht := mem_extChartAt_target (I := I) p
  have hs : (range I : Set E) =ᶠ[𝓝 (χ p)] χ.target :=
    (extChartAt_target_eventuallyEq (I := I) (x := p)).symm
  have hb : lieBracketWithin ℝ (vectorEntry I p X) (vectorEntry I p Y) χ.target (χ p) = 0 := by
    simp only [lieBracketWithin_eq]
    rw [vectorEntry_apply (mem_extChartAt_source p), vectorEntry_apply (mem_extChartAt_source p),
      sub_eq_zero]
    have h₁ := normal_entry_deriv hg hy (X p)
    have h₂ := normal_entry_deriv hg hx (Y p)
    rw [hP.metric.christoffel_symm hP.mem] at h₂
    exact add_right_cancel (h₁.trans h₂.symm)
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, preimage_univ, univ_inter]
  have hX := entry_eq_pullback X p
  have hY := entry_eq_pullback Y p
  dsimp only [χ] at hs hb
  rw [lieBracketWithin_congr_set hs]
  simp only [lieBracketWithin_eq] at hb ⊢
  rw [← fderivWithin_congr hX (hX ht), ← fderivWithin_congr hY (hY ht),
    ← hX ht, ← hY ht, hb, map_zero]

theorem tangent_derivative_apply (hg : SmoothMetric I g) (p : M)
    (Y : ∀ q : M, TangentSpace I q) (u : TangentSpace I p) :
    chartD I p p (hg.vectorDerivative Y p u) =
      fderivWithin ℝ (vectorEntry I p Y) (extChartAt I p).target (extChartAt I p p)
        (chartD I p p u) +
      christoffel (hg.representative p) (extChartAt I p p) (chartD I p p u)
        (chartD I p p (Y p)) := by
  unfold SmoothMetric.vectorDerivative vectorDerivativeInChart
  exact (chartD_invertible I (mem_extChartAt_source p)).self_apply_inverse _

theorem tangent_add (hg : SmoothMetric I g)
    (hX : MDifferentiableAt I I.tangent (T% X) p) (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (u : TangentSpace I p) :
    hg.vectorDerivative (X + Y) p u = hg.vectorDerivative X p u + hg.vectorDerivative Y p u := by
  have he : vectorEntry I p (X + Y) = vectorEntry I p X + vectorEntry I p Y := by
    funext z
    unfold vectorEntry
    simp
  apply (chartD_invertible I (mem_extChartAt_source p)).injective
  rw [map_add, tangent_derivative_apply, tangent_derivative_apply, tangent_derivative_apply, he,
    fderivWithin_add (uniqueDiffWithinAt_extChartAt_target p) (vector_entry_diff hX)
      (vector_entry_diff hY), add_apply, Pi.add_apply, map_add, map_add]
  abel

theorem tangent_leibniz (hg : SmoothMetric I g) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p) (u : TangentSpace I p) :
    hg.vectorDerivative (f • Y) p u =
      f p • hg.vectorDerivative Y p u + mvfderiv I f p u • Y p := by
  have he : vectorEntry I p (f • Y) =
      (f ∘ (extChartAt I p).symm) • vectorEntry I p Y := by
    funext z
    unfold vectorEntry
    simp only [Pi.smul_apply', map_smul, Function.comp_apply]
  apply (chartD_invertible I (mem_extChartAt_source p)).injective
  rw [map_add, map_smul, map_smul, tangent_derivative_apply, tangent_derivative_apply, he,
    fderivWithin_smul (uniqueDiffWithinAt_extChartAt_target p) (scalar_entry_diff hf)
      (vector_entry_diff hY), add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    scalar_entry_deriv hf, Function.comp_apply, extChartAt_to_inv,
    vectorEntry_apply (mem_extChartAt_source p), Pi.smul_apply', map_smul, map_smul, smul_add]
  abel

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]

/-- At the centre of a normal frame our fibre endomorphism is the curvature
with the standard bracket correction in the commutator. -/
theorem curvatureMap_eq [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V I]
    {D : CovariantDerivative I A V} {s : ∀ q, V q} {U : Set M}
    (hg : SmoothMetric I g) (hd : SmoothConnection D)
    (ho : IsOpen U) (hp : p ∈ U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0)
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U) :
    curvatureMap D X Y p (s p) =
      commutator D X Y s p - D s p (mlieBracket I X Y p) := by
  rw [curvatureMap_apply hg hd ho hp hX hY hx hy hs, normal_bracket hg hx hy, map_zero, sub_zero]

def baseDerivative (hg : SmoothMetric I g) (D : CovariantDerivative I A V)
    (G : ∀ q : M, TangentSpace I q →L[ℝ] V q)
    (u : TangentSpace I p) (Y : ∀ q : M, TangentSpace I q) : V p :=
  D (fun q => G q (Y q)) p u - G p (hg.vectorDerivative Y p u)

set_option backward.isDefEq.respectTransparency false in
theorem tensorial_baseDerivative (hg : SmoothMetric I g) (D : CovariantDerivative I A V)
    {G : ∀ q : M, TangentSpace I q →L[ℝ] V q}
    (hG : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] A))
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (G q)) p) (u : TangentSpace I p) :
    TensorialAt I E (baseDerivative hg D G u) p where
  smul {f Y} hf hY := by
    have hc : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% (fun q => G q (Y q))) p :=
      MDifferentiableAt.clm_bundle_apply (b := id) (ϕ := G) (v := Y) hG hY
    have he : (fun q => G q ((f • Y) q)) = f • (fun q => G q (Y q)) :=
      funext fun q => map_smul (G q) (f q) (Y q)
    rw [baseDerivative, baseDerivative, he, D.isCovariantDerivativeOnUniv.leibniz hc hf,
      tangent_leibniz hg hf hY, map_add, map_smul, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_sub]
    abel
  add {X Y} hX hY := by
    have hc : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% (fun q => G q (X q))) p :=
      MDifferentiableAt.clm_bundle_apply (b := id) (ϕ := G) (v := X) hG hX
    have hd : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% (fun q => G q (Y q))) p :=
      MDifferentiableAt.clm_bundle_apply (b := id) (ϕ := G) (v := Y) hG hY
    have he : (fun q => G q ((X + Y) q)) = (fun q => G q (X q)) + (fun q => G q (Y q)) :=
      funext fun q => map_add (G q) (X q) (Y q)
    rw [baseDerivative, baseDerivative, baseDerivative, he, D.isCovariantDerivativeOnUniv.add hc hd,
      tangent_add hg hX hY, map_add, add_apply]
    abel

/-- The two genuine base inputs of the covariant derivative of a bundle map. -/
def baseDifferential (hg : SmoothMetric I g) (D : CovariantDerivative I A V)
    (G : ∀ q : M, TangentSpace I q →L[ℝ] V q)
    (hG : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] A))
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (G q)) p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] V p := by
  letI : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le
    (show (1 : ℕ∞ω) + 1 ≤ ∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact
    { toFun := fun u => (TensorialAt.mkHom _ p (tensorial_baseDerivative hg D hG u)).toLinearMap
      map_add' := by
        intro u v
        ext w
        change baseDerivative hg D G (u + v) (extend E w) =
          baseDerivative hg D G u (extend E w) + baseDerivative hg D G v (extend E w)
        simp only [baseDerivative, map_add]
        abel
      map_smul' := by
        intro r u
        ext w
        change baseDerivative hg D G (r • u) (extend E w) = r • baseDerivative hg D G u (extend E w)
        simp only [baseDerivative, map_smul, smul_sub] }

theorem baseDifferential_apply (hg : SmoothMetric I g) (D : CovariantDerivative I A V)
    {G : ∀ q : M, TangentSpace I q →L[ℝ] V q}
    (hG : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] A))
      (fun q => TotalSpace.mk' (E →L[ℝ] A) q (G q)) p)
    (u : TangentSpace I p) (hY : MDifferentiableAt I I.tangent (T% Y) p) :
    baseDifferential hg D G hG u (Y p) =
      D (fun q => G q (Y q)) p u - G p (hg.vectorDerivative Y p u) := by
  letI : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le
    (show (1 : ℕ∞ω) + 1 ≤ ∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact TensorialAt.mkHom_apply (tensorial_baseDerivative hg D hG u) hY

end Curvature.Current
