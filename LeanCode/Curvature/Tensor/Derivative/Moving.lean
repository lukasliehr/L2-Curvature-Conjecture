import Curvature.Tensor.Derivative.Second

/-!
# A frame parallel to first order

Use the curve of linear operators `I + t Γ` in the model space. The frame
at parameter `t` uses its inverse, which exists near zero. We get one family
of component maps valid simultaneously for tensors of every variance, so
ordinary differentiation suffices for product and contraction rules.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {F : Field E M r s} {X : TangentField E M} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

def motion (L : Lin E E) (t : ℝ) : Lin E E := ContinuousLinearMap.id ℝ E + t • L

omit [FiniteDimensional ℝ E] in
@[simp] theorem motion_zero (L : Lin E E) : motion L 0 = ContinuousLinearMap.id ℝ E := by
  simp [motion]

omit [FiniteDimensional ℝ E] in
theorem motion_deriv (L : Lin E E) : HasDerivAt (motion L) L 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const L).const_add (ContinuousLinearMap.id ℝ E)

theorem motion_invertible (L : Lin E E) : ∀ᶠ t in 𝓝 0, (motion L t).IsInvertible := by
  letI := FiniteDimensional.complete ℝ E
  have h : motion L 0 ∈ range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    ⟨ContinuousLinearEquiv.refl _ _, (motion_zero L).symm⟩
  exact (motion_deriv L).continuousAt.eventually (ContinuousLinearEquiv.isOpen.eventually_mem h)

theorem motion_inverse_deriv (L : Lin E E) :
    HasDerivAt (fun t => (motion L t).inverse) (-L) 0 := by
  letI := FiniteDimensional.complete ℝ E
  have h₀ : (motion L 0).IsInvertible := ⟨ContinuousLinearEquiv.refl _ _, (motion_zero L).symm⟩
  have h := (h₀.contDiffAt_map_inverse (n := 1) |>.differentiableAt one_ne_zero).comp 0
    (motion_deriv L).differentiableAt
  have e : (fun t => (motion L t).comp ((motion L t).inverse)) =ᶠ[𝓝 0]
      (fun _ => ContinuousLinearMap.id ℝ E) :=
    (motion_invertible L).mono fun _ ht => ht.self_comp_inverse
  have hd := ((motion_deriv L).clm_comp h.hasDerivAt).congr_of_eventuallyEq e.symm
  have he := hd.unique (hasDerivAt_const _ _)
  simp only [Function.comp_apply, motion_zero, ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at he
  rw [← eq_neg_of_add_eq_zero_right he]
  exact h.hasDerivAt

omit [FiniteDimensional ℝ E] in
theorem frameMatrix_id (b : Basis ι ℝ E) :
    frameMatrix b (ContinuousLinearMap.id ℝ E) = 1 := by
  ext i j
  rw [frameMatrix_apply, ContinuousLinearMap.id_apply, Module.Basis.dualBasis_apply_self,
    Matrix.one_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

theorem frameMatrix_jet (b : Basis ι ℝ E) {c : ℝ → Lin E E} {L : Lin E E}
    (h : HasDerivAt c L 0) (he : c 0 = ContinuousLinearMap.id ℝ E) :
    MatrixJet (fun t => frameMatrix b (c t)) 1 (frameMatrix b L) := by
  refine ⟨by rw [he, frameMatrix_id], fun i j => ?_⟩
  have hd := h.clm_apply (hasDerivAt_const (0 : ℝ) (b j))
  simp only [ContinuousLinearMap.map_zero, add_zero] at hd
  simp only [frameMatrix_apply]
  exact (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hd

/-- At time zero this is the ordinary component array. -/
def along (b : Basis ι ℝ E) (g : BilinearField I₀ M) (χ : OpenPartialHomeomorph M E)
    (x v : E) (F : Field E M r s) (t : ℝ) : Entries ι r s :=
  let L := motion (christoffel (coefficients χ g) x v) t
  act (frameMatrix b L) (frameMatrix b L.inverse) (chartArray b χ F (x + t • v))

theorem along_jet (_hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) (v : E) :
    MatrixJet (along b g χ (χ p) v F) (chartArray b χ F (χ p)) (covarAt b g χ F (χ p) v) := by
  let L := christoffel (coefficients χ g) (χ p) v
  have h₁ := frameMatrix_jet b (motion_deriv L) (motion_zero L)
  have h₂ := frameMatrix_jet b (motion_inverse_deriv L) (by simp)
  have en : frameMatrix b (-L) = -frameMatrix b L := map_neg (LinearMap.toMatrix b b) L.toLinearMap
  rw [en] at h₂
  have hc : HasDerivAt (fun t : ℝ => χ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (χ p)
  have h := chartArray_jet b hχ hU hF hp hu hc (by simp)
  have ha := ((h₁.power r).mul h).mul (h₂.power s)
  have hneg : powerDifferential s 1 (-frameMatrix b L) = -infinitesimal s (frameMatrix b L) :=
    infinitesimal_neg _ _
  simp only [powerMatrix_one, Matrix.one_mul, Matrix.mul_one, hneg, Matrix.mul_neg,
    ← sub_eq_add_neg] at ha
  rw [add_comm _ (directional b χ F (χ p) v)] at ha
  exact ha

omit [FiniteDimensional ℝ E] in
theorem moved_basis (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (L : Lin E E) (hi : L.IsInvertible) :
    ∃ B : Basis ι ℝ (TangentSpace I₀ p),
      transition (coordinateBasis hχ hp b) B = frameMatrix b L ∧
      transition B (coordinateBasis hχ hp b) = frameMatrix b L.inverse := by
  obtain ⟨e, rfl⟩ := hi
  refine ⟨coordinateBasis hχ hp (b.map e.symm.toLinearEquiv), ?_, ?_⟩
  · ext a i
    rw [Tensor.transition_apply, dual_coordinateBasis, coordinateBasis_apply,
      LinearMap.comp_apply, frameMatrix_apply]
    change (b.map e.symm.toLinearEquiv).dualBasis a
      (differential hχ hp ((differential hχ hp).symm (b i))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply, Module.Basis.map_repr,
      Module.Basis.dualBasis_apply]
    rfl
  · ext a i
    rw [Tensor.transition_apply, dual_coordinateBasis, coordinateBasis_apply,
      LinearMap.comp_apply, frameMatrix_apply, ContinuousLinearMap.inverse_equiv]
    change b.dualBasis a (differential hχ hp ((differential hχ hp).symm _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, Module.Basis.map_apply]
    rfl

/-- All tensors, independently of rank, may be evaluated in the very same
frame near time zero. We never need a global frame. -/
theorem along_components (b : Basis ι ℝ E) (g : BilinearField I₀ M)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) (hU : IsOpen U) (hu : p ∈ U) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ q ∈ U, ∃ B : Basis ι ℝ (TangentSpace I₀ q),
      q = χ.symm (χ p + t • v) ∧
      ∀ (r s : ℕ) (F : Field E M r s) I J,
        along b g χ (χ p) v F t I J = components B r s (F q) (I, J) := by
  have hc : Continuous (fun t : ℝ => χ p + t • v) := by fun_prop
  have he : χ p + (0 : ℝ) • v ∈ χ.target ∩ χ.symm ⁻¹' U := by
    simpa only [zero_smul, add_zero, mem_inter_iff, mem_preimage, χ.left_inv hp] using
      And.intro (χ.map_source hp) hu
  let L := christoffel (coefficients χ g) (χ p) v
  filter_upwards [motion_invertible L, hc.continuousAt.eventually
    ((χ.isOpen_inter_preimage_symm hU).eventually_mem he)] with t ht hx
  obtain ⟨B, h₁, h₂⟩ := moved_basis b hχ (χ.map_target hx.1) _ ht
  refine ⟨_, hx.2, B, rfl, fun r s F I J => ?_⟩
  rw [components_transition (coordinateBasis hχ (χ.map_target hx.1) b), h₁, h₂, along, act_apply]
  have hentry (A : Fin r → ι) (D : Fin s → ι) : chartArray b χ F (χ p + t • v) A D =
      components (coordinateBasis hχ (χ.map_target hx.1) b) r s (F (χ.symm (χ p + t • v))) (A, D) := by
    rw [← inChart_apply b hχ (χ.map_target hx.1), χ.right_inv hx.1]
    rfl
  simp only [hentry]
  rfl

end Curvature.Tensor
