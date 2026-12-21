import Curvature.Parabolic.Graph.CoefficientMap.Smooth

/-!
# Compact coefficient sets with quadratic bounds

The upper bound controls the Frobenius norm in an orthonormal
eigenbasis. The lower bound places the entire closed set in the
open smooth locus.
-/

open Filter Set Metric Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (Mat form)
open Einstein (Sym symmetric)

def compactSet (ρ M : ℝ) : Set Input :=
  {z | (∀ v, form (G z) v v ∈ Icc ((3/4:ℝ)*‖v‖^2) ((5/4:ℝ)*‖v‖^2)) ∧
    (∀ i, ‖D z i‖ ≤ M) ∧ ‖K z‖ ≤ M ∧ ‖P z‖ ≤ ρ}

variable {ρ M ρ' M' : ℝ} {z : Input}

theorem compactSet_mono (hρ : ρ ≤ ρ') (hM : M ≤ M') :
    compactSet ρ M ⊆ compactSet ρ' M' :=
  fun _ h => ⟨h.1,fun i => (h.2.1 i).trans hM,h.2.2.1.trans hM,h.2.2.2.trans hρ⟩

theorem compactSet_nonempty (hρ : 0 ≤ ρ) (hM : 0 ≤ M) : (compactSet ρ M).Nonempty := by
  let e : Sym 3 := symmetric 1 Matrix.isSymm_one
  let A : Matrices := WithLp.toLp 1 (Sum.elim (fun _ => 0) ![e,0])
  let u : Input := WithLp.toLp 1 (A,0)
  refine ⟨u,?_,?_,?_,?_⟩
  · intro v
    change form 1 v v ∈ _
    rw [form_one,real_inner_self_eq_norm_sq]
    exact ⟨by linarith [sq_nonneg ‖v‖],by linarith [sq_nonneg ‖v‖]⟩
  · intro i
    change ‖(0 : Mat 3)‖ ≤ M
    rwa [norm_zero]
  · change ‖(0 : Mat 3)‖ ≤ M
    rwa [norm_zero]
  · change ‖(0 : Plane)‖ ≤ ρ
    rwa [norm_zero]

theorem compactSet_subset : compactSet ρ M ⊆ V := by
  intro z hz
  refine mem_of_positive (Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (G_symm z),?_⟩)
  intro v hv
  let x : Ambient := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h => hv (congrArg (fun y : Ambient => y.ofLp) h)
  have hh := (mul_pos (by norm_num : (0:ℝ) < 3/4)
    (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (hz.1 x).1
  rw [form_dot] at hh
  rw [star_trivial]
  exact hh

theorem compactSet_closed (ρ M : ℝ) : IsClosed (compactSet ρ M) := by
  have hc (v : Ambient) : Continuous (fun w => form (G w) v v) :=
    (contDiff_iff_contDiffAt.mpr fun _ =>
      form_smooth G.contDiff.contDiffAt contDiffAt_const contDiffAt_const).continuous
  simp only [compactSet,setOf_and,setOf_forall]
  exact (isClosed_iInter fun v => isClosed_Icc.preimage (hc v)).inter
    ((isClosed_iInter fun i => isClosed_le (matrix (.inl i)).continuous.norm
      continuous_const).inter ((isClosed_le K.continuous.norm continuous_const).inter
        (isClosed_le P.continuous.norm continuous_const)))

theorem compactSet_metric (hz : z ∈ compactSet ρ M) : ‖G z‖ ≤ 3 := by
  have hb (v : Ambient) : v.ofLp ⬝ᵥ (G z) *ᵥ v.ofLp ∈
      Icc ((3/4:ℝ)*‖v‖^2) ((5/4:ℝ)*‖v‖^2) := by rw [← form_dot]; exact hz.1 v
  obtain ⟨b,l,hl,he,_⟩ := (positive_matrix_bounds (G_symm z) (by norm_num : (0:ℝ) < 3/4)
    (by norm_num : (3:ℝ)/4 ≤ 5/4) hb).1
  have hu (i : Fin 3) : ‖euclideanOperator (G z) (b i)‖ ≤ 5/4 := by
    have hh : euclideanOperator (G z) (b i) = l i • b i := by
      rw [euclideanOperator_apply,he]
      rfl
    rw [hh,norm_smul,b.orthonormal.1 i,mul_one,
      Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 3/4).trans (hl i).1)]
    exact (hl i).2
  apply le_of_sq_le_sq _ (by norm_num)
  rw [matrix_basis_sum _ b]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)).trans ?_
  norm_num

theorem compactSet_compact (ρ M : ℝ) : IsCompact (compactSet ρ M) := by
  apply (isCompact_closedBall (0 : Input) (3*M+(3+M)+ρ)).of_isClosed_subset (compactSet_closed ρ M)
  intro z hz
  rw [mem_closedBall_zero_iff,input_norm]
  have hd : (∑ i, ‖D z i‖) ≤ 3*M := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz.2.1 i)
  exact add_le_add (add_le_add hd (add_le_add (compactSet_metric hz) hz.2.2.1)) hz.2.2.2

end Curvature.Parabolic.Graph.Coefficient
