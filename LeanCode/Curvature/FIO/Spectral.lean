import Curvature.FIO.Spectral.Density

/-!
# One punctured sequence in the intersection of the spectral spaces

Lemma 9.13(b) (`st:operator-b:spectral-core`). Approximate the sum
of the value and radius coordinates and divide the same test by
one plus the radius. The two componentwise inequalities are applied
to the difference of the graph elements.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.FIO.Spectral
open Initial.Inversion (S₀)
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

def unweight (u : S₀) : S₀ := by
  let f (ξ : X) := (1 + ‖ξ‖)⁻¹ • u.val ξ
  refine ⟨f,S₀.of_punctured ?_ (by simp [f,S₀.at_zero]) (S₀.compact u)
    (S₀.away u) (fun ξ _ h => by simp [f,image_eq_zero_of_notMem_tsupport h])⟩
  intro ξ hξ
  have hn : ContDiffAt ℝ ∞ (fun z : X => ‖z‖) ξ := contDiffAt_norm ℝ (show ξ ≠ 0 from hξ)
  exact (((contDiffAt_const.add hn).inv (by positivity : 1 + ‖ξ‖ ≠ 0)).smul
    (S₀.smooth u).contDiffAt).contDiffWithinAt

def joint : X₁ →L[ℂ] H := value + radius

theorem joint_ae (h : X₁) (i : Fin 2) :
    ⇑(joint h i) =ᵐ[volume] fun ξ => (1 + ‖ξ‖) • value h i ξ := by
  change ⇑(value h i + radius h i) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (value h i) (radius h i),radius_ae h i] with ξ he hr
  rw [he,Pi.add_apply,hr,add_smul,one_smul]

theorem joint_test (u : Core) :
    joint (includeCore fun i => unweight (u i)) = ordinary u := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  refine (joint_ae _ i).trans (EventuallyEq.trans ?_ (entry_ae (u i)).symm)
  filter_upwards [entry_ae (unweight (u i))] with ξ he
  change (1 + ‖ξ‖) • entry (unweight (u i)) ξ = _
  rw [he]
  exact smul_inv_smul₀ (by positivity : 1 + ‖ξ‖ ≠ 0) _

private theorem pair_le {x y : H} (he : ∀ i, ∀ᵐ ξ ∂volume, ‖x i ξ‖ ≤ ‖y i ξ‖) :
    ‖x‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le (he i)) 2

theorem value_le (h : X₁) : ‖value h‖ ≤ ‖joint h‖ := by
  refine pair_le fun i => ?_
  filter_upwards [joint_ae h i] with ξ he
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖)]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

theorem radius_le (h : X₁) : ‖radius h‖ ≤ ‖joint h‖ := by
  refine pair_le fun i => ?_
  filter_upwards [joint_ae h i,radius_ae h i] with ξ he hr
  rw [hr,he,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

theorem graph_comparison (h : X₁) :
    ‖joint h‖ ≤ ‖value h‖ + ‖radius h‖ ∧ ‖value h‖ + ‖radius h‖ ≤ 2 * ‖joint h‖ :=
  ⟨norm_add_le ..,(add_le_add (value_le h) (radius_le h)).trans_eq (two_mul _).symm⟩

theorem simultaneous (h : X₁) :
    ∃ u : ℕ → Core, Tendsto (fun n =>
      ‖ordinary (u n) - value h‖ + ‖radius (includeCore (u n)) - radius h‖) atTop (𝓝 0) := by
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp (ordinary_dense (joint h))
  choose v hv using hy
  let u := fun n i => unweight (v n i)
  have he (n) : joint (includeCore (u n)) = y n := (joint_test (v n)).trans (hv n)
  have hl : Tendsto (fun n => 2 * ‖y n - joint h‖) atTop (𝓝 0) := by
    simpa using ((ht.sub (tendsto_const_nhds (x := joint h))).norm.const_mul (2:ℝ))
  refine ⟨u,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => by positivity) fun n => ?_⟩
  have hb := (graph_comparison (includeCore (u n) - h)).2
  rw [map_sub,map_sub,map_sub,he,core_value] at hb
  exact hb

theorem intersection_dense : DenseRange includeCore := by
  intro h
  obtain ⟨u,hu⟩ := simultaneous h
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => includeCore (u n),fun n => ⟨_,rfl⟩,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) fun n => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [graph_norm,map_sub,map_sub,core_value]
  nlinarith only [mul_nonneg (norm_nonneg (ordinary (u n) - value h))
    (norm_nonneg (radius (includeCore (u n)) - radius h))]

end Curvature.FIO.Spectral
