import Curvature.Measure.Mollifier.Translation
import Curvature.Restart.Completed.Spaces.Approximation
import Curvature.Restart.Completed.Spaces.Graph

/-!
# Density of compact smooth pairs

Step 3 of `st:restart:completed-wave:spaces`. Pairs of compact smooth complex functions are dense
in `E₀`, in `E_*` and in the intersection with the sum norm. The position is approximated in both
norms at once. The velocity is approximated in `L²`, in `Ḣ¹` or in both.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Restart.Completed

open Sobolev Sobolev.Homogeneous
open Extension.Ball.Density (eLpNorm_gradient_le_sum)

section Tests

/-- The class of a compact smooth function in `Ḣ¹`. -/
def testClass (φ : Test ℂ) : HomOne := equivalence ℂ ℂ (ι ℂ φ)

theorem testClass_value (φ : Test ℂ) : ((testClass φ).value : Domain 3 → ℂ) =ᵐ[volume] φ := by
  rw [testClass,DotH1.value_equivalence,J_ι]
  exact testValue_ae ℂ φ

theorem testClass_gradient (φ : Test ℂ) :
    ((testClass φ).gradient : Domain 3 → Gradient 3 ℂ) =ᵐ[volume] classicalGradient φ := by
  have h : (testClass φ).gradient = testGradient ℂ φ :=
    congrArg Subtype.val ((equivalence ℂ ℂ).symm_apply_apply (ι ℂ φ))
  rw [h]
  exact testGradient_ae ℂ φ

theorem test_square (φ : Test ℂ) : MemLp φ 2 volume :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

/-- The class of a compact smooth function in `L²`. -/
def testSquare (φ : Test ℂ) : Square ℂ := (test_square φ).toLp φ

/-- The array of classical second derivatives `∂_i∂_ju`. -/
def secondArray (u : Domain 3 → ℂ) (x : Domain 3) : Gradient 3 (Gradient 3 ℂ) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => fderiv ℝ (fun y => fderiv ℝ u y (axis j)) x (axis i)

theorem test_first (φ : Test ℂ) (j : Fin 3) : ContDiff ℝ ∞ fun y => fderiv ℝ φ y (axis j) :=
  (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const

theorem secondArray_mem (φ : Test ℂ) : MemLp (secondArray φ) 2 volume := by
  refine memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr fun j => ?_
  exact (((test_first φ j).continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv_apply ℝ (axis j)).fderiv_apply ℝ (axis i))

/-- The class of the classical second derivatives. -/
def testHessian (φ : Test ℂ) : Hessians := (secondArray_mem φ).toLp _

theorem test_isHessian (φ : Test ℂ) : IsHessian (testClass φ) (testHessian φ) := by
  intro i j
  refine (hasWeakDeriv_of_contDiffOn ((test_first φ j).of_le (by simp)).contDiffOn (axis i)).congr
    (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
  · filter_upwards [testClass_gradient φ] with x hx
    rw [hx]
    rfl
  · filter_upwards [(secondArray_mem φ).coeFn_toLp] with x hx
    rw [testHessian,hx]
    rfl

/-- A compact smooth pair as an element of `E₀`. -/
def energyTest (z : Test ℂ × Test ℂ) : Energy := WithLp.toLp 1 (testClass z.1,testSquare z.2)

/-- A compact smooth pair as an element of `E_*`. -/
def graphTest (η : Ioc (0:ℝ) 1) (z : Test ℂ × Test ℂ) : Graph η :=
  Graph.mk (testClass z.1) (testClass z.2) (testHessian z.1) (test_isHessian z.1)

/-- A compact smooth pair as an element of the intersection. -/
def interTest (η : Ioc (0:ℝ) 1) (z : Test ℂ × Test ℂ) : Inter η :=
  ⟨WithLp.toLp 1 (energyTest z,graphTest η z),(Graph.position_mk (testClass z.1) (testClass z.2)
    (testHessian z.1) (test_isHessian z.1)).symm,by
    change (testSquare z.2 : Domain 3 → ℂ) =ᵐ[volume] (valueL (testClass z.2) : Domain 3 → ℂ)
    rw [valueL_apply]
    exact (test_square z.2).coeFn_toLp.trans (testClass_value z.2).symm⟩

end Tests

section Norms

theorem norm_sub_lt {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f g : Lp E p μ} {u : X → E} (hu : (f : X → E) =ᵐ[μ] u) {ε : ℝ}
    (h : eLpNorm (fun x => u x - g x) p μ < ENNReal.ofReal ε) : ‖f - g‖ < ε := by
  rw [Lp.norm_def,eLpNorm_congr_ae ((Lp.coeFn_sub f g).trans (hu.sub .rfl))]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- The norm of an array is small when its entries are. -/
theorem array_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Domain 3 → Gradient 3 E} (hA : ∀ j, AEStronglyMeasurable (fun x => A x j) volume)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ j, eLpNorm (fun x => A x j) 2 volume < ENNReal.ofReal δ) :
    eLpNorm A 2 volume < ENNReal.ofReal (4 * δ) := by
  refine (eLpNorm_gradient_le_sum (by norm_num) hA).trans_lt ?_
  refine (Finset.sum_le_sum fun j _ => (h j).le).trans_lt ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

end Norms

/-- Simultaneous approximation of the first and second derivatives of a position. -/
theorem position_approximation {v : HomOne} {H : Hessians} (h : IsHessian v H) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : Test ℂ, ‖testClass φ - v‖ < ε ∧ ‖testHessian φ - H‖ < ε := by
  have hδ : 0 < ε / 16 := by positivity
  obtain ⟨u,hk,hu,h₁,h₂⟩ := second_approximation (Lp.memLp v.value) v.weak.2 h
    (Lp.memLp v.gradient) (Lp.memLp H) (ENNReal.ofReal_pos.mpr hδ)
  let φ : Test ℂ := ⟨u,hu,hk,subset_univ _⟩
  have hf (j) : Continuous fun x => fderiv ℝ u x (axis j) := (test_first φ j).continuous
  have hs (i j) : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ u y (axis j)) x (axis i) :=
    ((test_first φ j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hG (j) := (memLp_piLp_iff.mp (Lp.memLp v.gradient) j).1
  have hH (i j) := (memLp_piLp_iff.mp (memLp_piLp_iff.mp (Lp.memLp H) i) j).1
  refine ⟨φ,?_,?_⟩
  · rw [← DotH1.norm_gradient,← gradientL_apply,map_sub]
    refine norm_sub_lt (testClass_gradient φ) ((array_lt (A := fun x =>
      classicalGradient φ x - v.gradient x) (fun j => (hf j).aestronglyMeasurable.sub (hG j)) hδ
        h₁).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  · refine norm_sub_lt (secondArray_mem φ).coeFn_toLp ((array_lt (A := fun x =>
      secondArray φ x - H x) (fun i => ?_) (show 0 < 4 * (ε / 16) by positivity)
        fun i => ?_).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    · have hm := memLp_piLp_iff.mp ((secondArray_mem φ).sub (Lp.memLp H)) i
      exact hm.1
    · exact array_lt (A := fun x => secondArray φ x i - H x i)
        (fun j => (hs i j).aestronglyMeasurable.sub (hH i j)) hδ (h₂ i)

theorem velocity_homogeneous (w : HomOne) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test ℂ, ‖testClass ψ - w‖ < ε := by
  have hd : DenseRange testClass :=
    (equivalence ℂ ℂ).surjective.denseRange.comp (ι_dense ℂ) (equivalence ℂ ℂ).continuous
  obtain ⟨ψ,hψ⟩ := Metric.denseRange_iff.mp hd w ε hε
  exact ⟨ψ,by rwa [dist_comm,dist_eq_norm] at hψ⟩

theorem velocity_square (w : Square ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test ℂ, ‖testSquare ψ - w‖ < ε := by
  obtain ⟨ψ,hψ⟩ := exists_test_approximation (by norm_num) (by norm_num) (Lp.memLp w) hε
  exact ⟨ψ,norm_sub_lt (test_square ψ).coeFn_toLp hψ⟩

/-- A velocity in both spaces is approximated in both norms. -/
theorem velocity_both {w₂ : Square ℂ} {w : HomOne}
    (h : (w₂ : Domain 3 → ℂ) =ᵐ[volume] (w.value : Domain 3 → ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test ℂ, ‖testClass ψ - w‖ < ε ∧ ‖testSquare ψ - w₂‖ < ε := by
  have hδ : 0 < ε / 4 := by positivity
  have hw : HasWeakGradient ⊤ (w₂ : Domain 3 → ℂ) w.gradient :=
    ⟨((Lp.memLp w₂).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j =>
      (w.weak.2 j).congr (ae_restrict_of_ae h.symm) .rfl⟩
  obtain ⟨u,hk,hu,h₀,h₁⟩ := Background.h1_approximation hw (Lp.memLp w₂) (Lp.memLp w.gradient)
  obtain ⟨n,h₂,h₃⟩ := ((h₀.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).and
    (eventually_all.mpr fun j =>
      (h₁ j).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ)))).exists
  let ψ : Test ℂ := ⟨u n,hu n,hk n,subset_univ _⟩
  have hG (j) := (memLp_piLp_iff.mp (Lp.memLp w.gradient) j).1
  refine ⟨ψ,?_,norm_sub_lt (test_square ψ).coeFn_toLp (h₂.trans_le
    (ENNReal.ofReal_le_ofReal (by linarith)))⟩
  rw [← DotH1.norm_gradient,← gradientL_apply,map_sub]
  refine norm_sub_lt (testClass_gradient ψ) ((array_lt (A := fun x =>
    classicalGradient ψ x - w.gradient x) (fun j =>
      (test_first ψ j).continuous.aestronglyMeasurable.sub (hG j)) hδ h₃).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith)))

section Dense

/-- Compact smooth pairs are dense in `E₀`. -/
theorem energy_dense : DenseRange energyTest := by
  refine Metric.denseRange_iff.mpr fun u ε hε => ?_
  obtain ⟨φ,hφ⟩ := velocity_homogeneous u.fst (half_pos hε)
  obtain ⟨ψ,hψ⟩ := velocity_square u.snd (half_pos hε)
  refine ⟨(φ,ψ),?_⟩
  rw [dist_comm,dist_eq_norm,WithLp.prod_norm_eq_of_L1]
  exact (add_lt_add hφ hψ).trans_eq (add_halves ε)

theorem graph_close {η : Ioc (0:ℝ) 1} (u : Graph η) {φ ψ : Test ℂ} {δ : ℝ}
    (h₁ : ‖testClass φ - Graph.position u‖ < δ) (h₂ : ‖testHessian φ - Graph.hessian u‖ < δ)
    (h₃ : ‖testClass ψ - Graph.velocity u‖ < δ) : ‖graphTest η (φ,ψ) - u‖ < 3 * δ := by
  rw [Graph.norm_eq]
  simp only [map_sub,graphTest,Graph.position_mk,Graph.velocity_mk,Graph.hessian_mk,
    DotH1.norm_gradient]
  have h := mul_le_of_le_one_left (norm_nonneg (testClass φ - Graph.position u)) η.2.2
  linarith

/-- Compact smooth pairs are dense in `E_*`. -/
theorem graph_dense (η : Ioc (0:ℝ) 1) : DenseRange (graphTest η) := by
  refine Metric.denseRange_iff.mpr fun u ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨φ,h₁,h₂⟩ := position_approximation (Graph.isHessian u) hδ
  obtain ⟨ψ,h₃⟩ := velocity_homogeneous (Graph.velocity u) hδ
  refine ⟨(φ,ψ),?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (graph_close u h₁ h₂ h₃).trans_eq (by ring)

/-- Compact smooth pairs are dense in the intersection with the sum norm. -/
theorem inter_dense (η : Ioc (0:ℝ) 1) : DenseRange (interTest η) := by
  refine Metric.denseRange_iff.mpr fun u ε hε => ?_
  have hδ : 0 < ε / 5 := by positivity
  obtain ⟨hp,hv⟩ := u.2
  obtain ⟨φ,h₁,h₂⟩ := position_approximation (Graph.isHessian u.1.snd) hδ
  rw [valueL_apply] at hv
  obtain ⟨ψ,h₃,h₄⟩ := velocity_both hv hδ
  refine ⟨(φ,ψ),?_⟩
  have h₅ := graph_close u.1.snd h₁ h₂ h₃
  have h₆ : ‖energyTest (φ,ψ) - u.1.fst‖ < 2 * (ε / 5) := by
    rw [WithLp.prod_norm_eq_of_L1]
    change ‖testClass φ - u.1.fst.fst‖ + ‖testSquare ψ - u.1.fst.snd‖ < _
    rw [hp]
    linarith
  rw [dist_comm,dist_eq_norm]
  refine (inter_norm (interTest η (φ,ψ) - u)).trans_lt ?_
  change ‖energyTest (φ,ψ) - u.1.fst‖ + ‖graphTest η (φ,ψ) - u.1.snd‖ < ε
  linarith

end Dense

end Curvature.Restart.Completed
