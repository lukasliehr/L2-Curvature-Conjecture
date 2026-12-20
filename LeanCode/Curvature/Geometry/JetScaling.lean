import Curvature.Geometry.ConnectionScaling
import Curvature.Geometry.CapTransport

/-!
# Constant multiples of ordered covariant derivatives

Part 2, `st:fd008-1:jets`. We treat mixed fields too, with the
derivative slot prepended to the lower indices. Multiplication by zero
and the scalar case both use the same formula.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Tensor

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {b : Basis ι ℝ E}
    {F F' : Cap.Ambient I M r s} {c : ℝ}

theorem Coarea.RegularTensor.smul {k : ℕ∞ω} (hF : Coarea.RegularTensor I b k F) (c : ℝ) :
    Coarea.RegularTensor I b k (c • F) := by
  intro a x hx i j
  obtain ⟨f,U,ho,hu,hs,he⟩ := hF a x hx i j
  refine ⟨c • f,U,ho,hu,hs.const_smul c,fun y hy => ?_⟩
  rw [Pi.smul_apply,he hy]
  simp only [Coarea.tensorEntry,Pi.smul_apply,map_smul]

namespace Cap

theorem entries_smul (b : Basis ι ℝ E) (F : Ambient I M r s) (A : SmoothChart I M) (c : ℝ) :
    entries b (c • F) A = c • entries b F A := by
  funext x
  ext i j
  simp only [entries,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,map_smul]

section

variable {G G' : E → Form E} {X X' : E → Entries ι r s}
    {U V S : Set E} {x : E}

theorem advance_smul (hU : IsOpen U) (hV : IsOpen V) (hs : UniqueDiffOn ℝ S)
    (hu : S ⊆ U) (hv : S ⊆ V) (hX : SmoothArray X U) (hX' : SmoothArray X' V)
    (he : EqOn X' (c • X) S) (hx : x ∈ S) (hΓ : christoffel G x = christoffel G' x)
    (b : Basis ι ℝ E) : advance b G' X' x = c • advance b G X x := by
  have hd (i j) : fderiv ℝ (fun y => X' y i j) x = c • fderiv ℝ (fun y => X y i j) x := by
    have hh := fderiv_eqOn hs hV hU hv hu (hX' i j) ((hX i j).const_smul c)
      (fun y hy => congrArg (fun A => A i j) (he hy))
    exact (hh hx).trans (fderiv_fun_const_smul
      (((hX i j).contDiffAt (hU.mem_nhds (hu hx))).differentiableAt (by simp)) c)
  ext i j
  simp only [advance, Matrix.of_apply, Matrix.smul_apply, corrected_apply, hd, he hx,
    Pi.smul_apply, hΓ, smul_apply, smul_eq_mul, mul_add, mul_sub,
    Finset.mul_sum,mul_left_comm c]

end

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g h : BilinearField I M}
    (ha : HasChartExtensions I I (id : M → M))
    (hg : SmoothMetric I g) (hh : SmoothMetric I h)
    (hΓ : SameConnection I g h)

include hΓ in
theorem derivative_smul_of_eq (hF : Coarea.RegularTensor I b ∞ F)
    (hF' : Coarea.RegularTensor I b ∞ F') (he : F' = c • F) :
    derivative ha hh hF' = c • derivative ha hg hF := by
  subst F'
  funext p
  let R := chosen ha hg hF p
  let T := chosen ha hh hF' p
  have hR : MetricRepresentative I g p p R.metric R.domain :=
    ⟨mem_extChartAt_source p,R.mem,R.regular,R.metric_agrees⟩
  have hT : MetricRepresentative I h p p T.metric T.domain :=
    ⟨mem_extChartAt_source p,T.mem,T.regular,T.metric_agrees⟩
  let S := (extChartAt I p).target ∩ (R.domain ∩ T.domain)
  have hs : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_extChartAt_target p).inter (R.regular.isOpen.inter T.regular.isOpen)
  have he' : EqOn T.tensor (c • R.tensor) S := by
    intro x hx
    rw [T.agrees ⟨hx.1,hx.2.2⟩,entries_smul,Pi.smul_apply,Pi.smul_apply,
      R.agrees ⟨hx.1,hx.2.1⟩]
  have hx : extChartAt I p p ∈ S := ⟨mem_extChartAt_target p,R.mem,T.mem⟩
  have hv := advance_smul R.regular.isOpen T.regular.isOpen hs
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2) R.smooth T.smooth he' hx (hΓ hR hT) b
  rw [T.derivative_eq ha hh hF',Pi.smul_apply,R.derivative_eq ha hg hF]
  unfold Rep.value
  rw [← map_smul]
  congr 1
  funext ij
  exact congrArg (fun A => A ij.1 ij.2) hv

include hΓ in
theorem jets_smul (hF : Coarea.RegularTensor I b ∞ F) (c : ℝ) (j : ℕ) :
    (jets ha hh (hF.smul c) j).val = c • (jets ha hg hF j).val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact derivative_smul_of_eq ha hg hh hΓ (jets ha hg hF j).property
      (jets ha hh (hF.smul c) j).property ih

end Cap

end Curvature
