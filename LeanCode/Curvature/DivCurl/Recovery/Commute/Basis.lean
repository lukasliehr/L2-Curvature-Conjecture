import Curvature.Tensor.Derivative.Rules

/-!
# Independence of the model basis

For step 2 of `st:a21-intrinsic-recovery:bounds`, the momentum and
Codazzi identities and the ordered initial jets use different model
bases. A constant change of coordinates intertwines the moving arrays
at every nearby parameter. Differentiating gives the same tensor,
including for bases with different index types.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor
open Atlas Chart

variable {ι κ E M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {r s : ℕ}
    {b : Basis ι ℝ E} {F : Field E M r s} {χ : OpenPartialHomeomorph M E}
    {p : M}

local notation "I₀" => 𝓘(ℝ, E)

omit [Fintype ι] [DecidableEq ι] in
private theorem transition_model (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) :
    transition (coordinateBasis hχ hp b) (coordinateBasis hχ hp c) = transition b c := by
  ext i j
  rw [transition_apply, dual_coordinateBasis, LinearMap.comp_apply, coordinateBasis_apply]
  exact congrArg (c.dualBasis i) ((differential hχ hp).apply_symm_apply _)

private theorem chart_entries (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) {x : E} (hx : x ∈ χ.target)
    (F : Field E M r s) (A : Fin r → κ) (B : Fin s → κ) :
    inChart c χ F A B x =
      ∑ I : Fin r → ι, ∑ J : Fin s → ι,
        (∏ i, transition b c (A i) (I i)) * (∏ j, transition c b (J j) (B j)) *
        inChart b χ F I J x := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  simp only [inChart_apply b hχ hp, inChart_apply c hχ hp]
  rw [components_transition (coordinateBasis hχ hp b), transition_model, transition_model]

theorem RegularOn.changeBasis {U : Set M} {k : ℕ∞ω} (h : RegularOn b k F U)
    (c : Basis κ ℝ E) : RegularOn c k F U := by
  intro χ hχ A B
  exact (ContDiffOn.sum fun I _ => ContDiffOn.sum fun J _ =>
    contDiffOn_const.mul (h χ hχ I J)).congr fun _ hx => chart_entries b c hχ hx.1 F A B

private theorem transition_frameMatrix (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    (L : E →L[ℝ] E) :
    frameMatrix c L * transition b c = transition b c * frameMatrix b L := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [frameMatrix_apply, transition_apply]
  exact (evaluation_sum c ((c.dualBasis i).comp L.toLinearMap) (b j)).trans
    (evaluation_sum b (c.dualBasis i) (L (b j))).symm

private theorem array_changeBasis (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) {x : E} (hx : x ∈ χ.target) (F : Field E M r s) :
    chartArray c χ F x =
      powerMatrix r (transition b c) * chartArray b χ F x * powerMatrix s (transition c b) := by
  ext A B
  simp only [chartArray, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, powerMatrix]
  rw [chart_entries b c hχ hx, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable [FiniteDimensional ℝ E]

private theorem along_changeBasis (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    (g : BilinearField I₀ M) (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (v : E) (F : Field E M r s) :
    along c g χ (χ p) v F =ᶠ[𝓝 0] fun t =>
      powerMatrix r (transition b c) * along b g χ (χ p) v F t *
        powerMatrix s (transition c b) := by
  have hc : Continuous (fun t : ℝ => χ p + t • v) := by fun_prop
  have he : χ p + (0:ℝ) • v ∈ χ.target := by simpa using χ.map_source hp
  filter_upwards [hc.continuousAt.eventually (χ.open_target.eventually_mem he)] with t ht
  simp only [along, act, array_changeBasis b c hχ ht, ← Matrix.mul_assoc]
  rw [← powerMatrix_mul, transition_frameMatrix, powerMatrix_mul]
  simp only [Matrix.mul_assoc]
  rw [← powerMatrix_mul, ← transition_frameMatrix, powerMatrix_mul]

variable [IsManifold 𝓘(ℝ, E) ∞ M] {g : BilinearField 𝓘(ℝ, E) M}

theorem covAt_changeBasis (hg : SmoothMetric I₀ g) (hF : RegularOn b ∞ F univ)
    (c : Basis κ ℝ E) (p : M) (v : TangentSpace I₀ p) :
    covAt c hg F p v = covAt b hg F p v := by
  let χ := chartAt E p
  let w := modelDirection E p v
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  have h₁ := along_jet hg hχ hp isOpen_univ (mem_univ p) hF w
  have h₂ := along_jet hg hχ hp isOpen_univ (mem_univ p) (hF.changeBasis c) w
  have h₃ := ((matrixJet_const (powerMatrix r (transition b c))).mul h₁).mul
    (matrixJet_const (powerMatrix s (transition c b)))
  have he := (h₂.unique h₃ (along_changeBasis b c g hχ hp w F)).2
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at he
  apply (components (preferred c p) r s).injective
  funext ⟨A,B⟩
  rw [components_transition (preferred b p) (preferred c p) (covAt b hg F p v)]
  simp only [covAt, LinearEquiv.apply_symm_apply, preferred, transition_model]
  change covarAt c g χ F (χ p) w A B = _
  rw [he]
  simp only [Matrix.mul_apply, Finset.sum_mul, powerMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- Smooth mixed tensor fields have the same covariant derivative in
every model basis. The tangent bases used for components may also vary. -/
theorem covariantDerivative_changeBasis (hg : SmoothMetric I₀ g) (hF : RegularOn b ∞ F univ)
    (c : Basis κ ℝ E) : covariantDerivative c hg F = covariantDerivative b hg F := by
  funext p
  apply ext_insert (preferred b p)
  intro v
  rw [covariantDerivative_insert, covariantDerivative_insert, covAt_changeBasis hg hF]

end Curvature.Tensor
