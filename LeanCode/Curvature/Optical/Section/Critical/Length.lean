import Curvature.Optical.Section.Critical.Magnitude

/-!
# Slice traces of the length of a smooth section

Lemma `st:fd145-1:section-length`. The structure `Compatible` is a real or Hermitian metric
bundle with a compatible connection. The derivative length is the square sum of the covariant
derivatives over an orthonormal frame of the tangent space, and it does not depend on the frame.
Metric compatibility makes the two lengths a `Magnitude`, so the traces of that module apply.
Smooth maps into a Euclidean or Hermitian space are treated in the same way.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Section.Critical
open AngularCutoff.Metric (Compatible)
open Heat.Plane (X)
open ShortNull (LeafChart)

section Bundle
variable {𝕜 E H N : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ E H} [IsManifold J ∞ N] {g : BilinearField J N}
    {V : N → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
    (C : Compatible 𝕜 J V) (hg : IsRiemannian J g) {U : ∀ x, V x} {p : N}

/-- The square-sum length of the covariant derivative of a section, with the metric `g` in the
derivative slot. -/
def covariantLength (U : ∀ x, V x) (p : N) : ℝ :=
  √(∑ i, ‖C.D U p ((hg.exists_ortho p).choose i)‖ ^ 2)

/-- Every orthonormal frame gives the same length. -/
theorem covariantLength_frame (hU : C.Smooth U p) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Module.Basis κ ℝ (TangentSpace J p)} (hB : Observer.OrthoFrame (g p).toBilinForm B) :
    covariantLength C hg U p = √(∑ i, ‖C.D U p (B i)‖ ^ 2) := by
  letI : InnerProductSpace ℝ (V p) := InnerProductSpace.rclikeToReal 𝕜 (V p)
  let L : TangentSpace J p →ₗ[ℝ] V p := {
    toFun := C.D U p
    map_add' v w := by
      have h := C.direction hU 1 1 v w
      rwa [one_smul,one_smul,RCLike.ofReal_one,one_smul,one_smul] at h
    map_smul' r v := by
      have h := C.direction hU r 0 v 0
      rw [smul_zero,add_zero,RCLike.ofReal_zero,zero_smul,add_zero] at h
      rw [h,RingHom.id_apply]
      exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) r _).symm }
  exact congrArg Real.sqrt (Current.norm_sum_invariant (hg.exists_ortho p).choose_spec hB L)

/-- The covariant derivative in one direction. -/
theorem covariantLength_direction (hU : C.Smooth U p) (v : TangentSpace J p) :
    ‖C.D U p v‖ ≤ √(g p v v) * covariantLength C hg U p := by
  obtain ⟨B,hB⟩ := hg.exists_ortho p
  rw [covariantLength_frame C hg hU hB]
  change _ ≤ √((g p).toBilinForm v v) * _
  rw [hB.squared]
  have hs : C.D U p v = ∑ i, ((B.repr v i : ℝ) : 𝕜) • C.D U p (B i) := by
    have key : ∀ s : Finset _, C.D U p (∑ i ∈ s, B.repr v i • B i) =
        ∑ i ∈ s, ((B.repr v i : ℝ) : 𝕜) • C.D U p (B i) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
          have h := C.direction hU 0 0 0 0
          simpa using h
      | insert i s hi ih =>
          rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
          have h := C.direction hU (B.repr v i) 1 (B i) (∑ j ∈ s, B.repr v j • B j)
          rwa [one_smul,RCLike.ofReal_one,one_smul] at h
    conv_lhs => rw [← B.sum_repr v]
    exact key Finset.univ
  rw [hs]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,RCLike.norm_ofReal]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |B.repr v i|) (fun i => ‖C.D U p (B i)‖)
  simpa only [sq_abs] using h

/-- Metric compatibility relates the two lengths of a smooth section. -/
theorem bundle_magnitude (hU : ∀ p, C.Smooth U p) :
    Magnitude g (fun p => ‖U p‖) (covariantLength C hg U) where
  nonneg _ := norm_nonneg _
  smooth p := (AngularCutoff.Metric.square C (hU p)).1
  bound p v := by
    rw [(AngularCutoff.Metric.square C (hU p)).2 v,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * (‖C.D U p v‖ * ‖U p‖) := mul_le_mul_of_nonneg_left
        ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) two_pos.le
      _ ≤ 2 * (√(g p v v) * covariantLength C hg U p * ‖U p‖) := by
        gcongr
        exact covariantLength_direction C hg (hU p) v
      _ = _ := by ring

end Bundle

section Array
variable {E H N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ E H} [IsManifold J ∞ N] {g : BilinearField J N}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (hg : IsRiemannian J g) {U : N → F} {p : N}

/-- The square-sum length of the entrywise derivative of a map into a Euclidean space. -/
def arrayRate (U : N → F) (p : N) : ℝ :=
  √(∑ i, ‖mvfderiv J U p ((hg.exists_ortho p).choose i)‖ ^ 2)

theorem arrayRate_frame {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Module.Basis κ ℝ (TangentSpace J p)} (hB : Observer.OrthoFrame (g p).toBilinForm B) :
    arrayRate hg U p = √(∑ i, ‖mvfderiv J U p (B i)‖ ^ 2) :=
  congrArg Real.sqrt (Current.norm_sum_invariant (hg.exists_ortho p).choose_spec hB
    (mvfderiv J U p).toLinearMap)

theorem arrayRate_direction (v : TangentSpace J p) :
    ‖mvfderiv J U p v‖ ≤ √(g p v v) * arrayRate hg U p := by
  obtain ⟨B,hB⟩ := hg.exists_ortho p
  rw [arrayRate_frame hg hB]
  change _ ≤ √((g p).toBilinForm v v) * _
  rw [hB.squared]
  conv_lhs => rw [← B.sum_repr v,map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,norm_smul,Real.norm_eq_abs]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |B.repr v i|) (fun i => ‖mvfderiv J U p (B i)‖)
  simpa only [sq_abs] using h

/-- A smooth map into a Euclidean space and its entrywise derivative. -/
theorem array_magnitude (hU : ContMDiff J 𝓘(ℝ,F) ∞ U) :
    Magnitude g (fun p => ‖U p‖) (arrayRate hg U) where
  nonneg _ := norm_nonneg _
  smooth := (contDiff_norm_sq ℝ).contMDiff.comp hU
  bound p v := by
    have hd : mvfderiv J (fun q => ‖U q‖ ^ 2) p v = 2 * inner ℝ (U p) (mvfderiv J U p v) := by
      have h := mfderiv_comp_apply p ((contDiff_norm_sq ℝ (n := 1)).differentiable
        one_ne_zero (U p)).mdifferentiableAt (hU.mdifferentiable (by simp) p) v
      rw [mfderiv_eq_fderiv] at h
      refine h.trans ?_
      exact (DFunLike.congr_fun (hasStrictFDerivAt_norm_sq (U p)).hasFDerivAt.fderiv _).trans
        (by rw [smul_apply,innerSL_apply_apply,nsmul_eq_mul]; rfl)
    rw [hd,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * (‖U p‖ * ‖mvfderiv J U p v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
      _ ≤ 2 * (‖U p‖ * (√(g p v v) * arrayRate hg U p)) := by
        gcongr
        exact arrayRate_direction hg v
      _ = _ := by ring

end Array

section Trace
variable {𝕜 H N : Type*} [RCLike 𝕜] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold J ∞ N]
    {g : BilinearField J N} {w : N → ℝ} {D S T : ℝ} (Φ : LeafChart J g w D)
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3)))
    {V : N → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
    (C : Compatible 𝕜 J V) {U : ∀ x, V x}

/-- Lemma `st:fd145-1:section-length`. The section norms use the induced area of `w⁻¹(v)` and the
bulk norms the slice volume. The exponent `p` is any extended exponent between two and four. -/
theorem section_length (hS : GradientConstant S) (hT : HalfConstant T)
    (hU : ∀ p, C.Smooth U p) (h₂ : eLpNorm (fun p => ‖U p‖) 2 (Φ.riemannian.volumeMeasure b) < ⊤)
    (v : ℝ) :
    (eLpNorm (covariantLength C Φ.riemannian U) (3/2) (Φ.riemannian.volumeMeasure b) < ⊤ →
      eLpNorm (fun p => ‖U p‖) 2 (Φ.chart v).area ≤ ENNReal.ofReal (√(2*S) * D^2) *
        eLpNorm (covariantLength C Φ.riemannian U) (3/2) (Φ.riemannian.volumeMeasure b)) ∧
    (eLpNorm (covariantLength C Φ.riemannian U) 2 (Φ.riemannian.volumeMeasure b) < ⊤ →
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 4 → eLpNorm (fun p => ‖U p‖) p (Φ.chart v).area ≤
        ENNReal.ofReal (max 1 T * D^(7/2:ℝ)) *
          (eLpNorm (fun p => ‖U p‖) 2 (Φ.riemannian.volumeMeasure b) +
            eLpNorm (covariantLength C Φ.riemannian U) 2 (Φ.riemannian.volumeMeasure b))) :=
  ⟨fun _ => magnitude_critical Φ b (bundle_magnitude C Φ.riemannian hU) hS h₂ v,
    fun _ _ hp hp' => magnitude_range Φ b (bundle_magnitude C Φ.riemannian hU) hT v hp hp'⟩

end Trace
end Curvature.Optical.Section.Critical
