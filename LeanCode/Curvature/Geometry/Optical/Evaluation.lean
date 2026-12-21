import Curvature.Geometry.Optical.Forms
import Curvature.Geometry.ConnectionCoordinates

/-!
# Smooth tests and the derivative of a tensor evaluation

For st:geometry:optical-def, use smooth vector fields as tests on smaller
open sets. The derivative formula below is obtained by inserting one
vector at a time in the first lower slot.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Atlas Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U W : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {q : ℕ} {F G : Field E M 0 q}
    {X : Fin q → TangentField E M} {p : M}

local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem regular_mono {r : ℕ} {A : Field E M r q}
    (h : RegularOn b ∞ A U) (hw : W ⊆ U) : RegularOn b ∞ A W :=
  fun χ hχ i j => (h χ hχ i j).mono (inter_subset_inter_right _ (preimage_mono hw))

omit [FiniteDimensional ℝ E] in
theorem smooth_scalar_value {a : Field E M 0 0} (ho : IsOpen U) (ha : RegularOn b ∞ a U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun p => scalarEquiv _ (a p)) U := by
  intro p hp
  let c := chartAt E p
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hx : p ∈ c.source := mem_chart_source _ _
  have hu : c p ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source hx, show c.symm (c p) ∈ U by rwa [c.left_inv hx]⟩
  have H := (ha c hc Fin.elim0 Fin.elim0).contDiffAt ((c.isOpen_inter_preimage_symm ho).mem_nhds hu)
  apply ContMDiffAt.contMDiffWithinAt
  refine (H.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas hc hx)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, inChart_apply b hc hy, scalar_component]

theorem smooth_value (ho : IsOpen U) (hF : RegularOn b ∞ F U) (hX : ∀ i, SmoothOn (X i) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun p => value (F p) (fun i => X i p)) U := by
  induction q with
  | zero =>
    exact (smooth_scalar_value ho hF).congr fun x _ =>
      letI := tangent_finite I x
      value_scalar (F x) _
  | succ q ih =>
    refine (ih (X := fun i => X i.succ)
      (smooth_insert ho (hX 0) hF) (fun i => hX i.succ)).congr ?_
    intro x _
    letI := tangent_finite I x
    rw [value_insert]
    exact congrArg (value (F x)) (Fin.cons_self_tail (fun i => X i x)).symm

/-- Smoothness of the scalar tests recovers smooth chart components. -/
theorem regular_of_values (b : Basis ι ℝ E) (ho : IsOpen U)
    (H : ∀ (W : Set M), IsOpen W → W ⊆ U → ∀ X : Fin q → TangentField E M,
      (∀ i, SmoothOn (X i) W) →
      ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun p => value (F p) (fun i => X i p)) W) :
    RegularOn b ∞ F U := by
  intro χ hχ i j
  let X := fun k : Fin q => constantField χ (b (j k))
  have hs := H (χ.source ∩ U) (χ.open_source.inter ho) inter_subset_right X
    (fun k => (constantField_smooth hχ _).mono inter_subset_left)
  have hc := hs.comp ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono
    (show χ.target ∩ χ.symm ⁻¹' U ⊆ χ.target from inter_subset_left))
    (fun _ hx => ⟨χ.map_target hx.1, hx.2⟩)
  apply (contMDiffOn_iff_contDiffOn.mp hc).congr
  intro z hz
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hz.1
  have hv (k : Fin q) : X k p = coordinateBasis hχ hp b (j k) := by
    apply (differential hχ hp).injective
    rw [← vectorCoords_apply hχ hp, coordinateBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    exact constantField_coords hχ _ (χ.map_source hp)
  rw [Function.comp_apply, χ.left_inv hp, inChart_apply b hχ hp, components_eq_evaluate,
    Subsingleton.elim ((coordinateBasis hχ hp b).dualBasis ∘ i) Fin.elim0]
  exact congrArg (value (F p)) (funext fun k => (hv k).symm)

/-- Product rule on all lower slots, including the empty product. -/
theorem covAlong_value (hg : SmoothMetric I g) (ho : IsOpen U) (hp : p ∈ U)
    (hF : RegularOn b ∞ F U) (Z : TangentField E M) (hX : ∀ i, SmoothOn (X i) U) :
    value (covAlong b hg Z F p) (fun i => X i p) =
      Curvature.act Z (fun x => value (F x) (fun i => X i x)) p -
        ∑ i, value (F p) (Function.update (fun j => X j p) i (hg.cov Z (X i) p)) := by
  letI := tangent_finite I p
  induction q with
  | zero =>
    have he : (fun x => value (F x) (fun i => X i x)) =
        (fun x => scalarEquiv _ (F x)) := by
      funext x
      letI := tangent_finite I x
      exact value_scalar _ _
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, he, value_scalar,
      covAlong_scalar_value hg Z ho hp hF]
  | succ q ih =>
    let A : Field E M 0 q := fun x => Tensor.insert 0 (X 0 x) (F x)
    let Y : Fin q → TangentField E M := fun i => X i.succ
    have H := ih (F := A) (X := Y) (smooth_insert ho (hX 0) hF) (fun i => hX i.succ)
    have he : (fun x => value (A x) (fun i => Y i x)) =
        (fun x => value (F x) (fun i => X i x)) := by
      funext x
      letI := tangent_finite I x
      rw [show A x = _ from rfl, value_insert]
      exact congrArg (value (F x)) (Fin.cons_self_tail (fun i => X i x))
    have hu (i : Fin q) :
        value (A p) (Function.update (fun j => Y j p) i (hg.cov Z (Y i) p)) =
        value (F p) (Function.update (fun j => X j p) i.succ (hg.cov Z (X i.succ) p)) := by
      unfold A
      rw [value_insert, Fin.cons_update]
      exact congrArg (fun w => value (F p) (Function.update w i.succ
        (hg.cov Z (X i.succ) p))) (Fin.cons_self_tail (fun j => X j p))
    have hi (B : Tensor (TangentSpace I p) 0 (q+1)) (v : TangentSpace I p) :
        value (Tensor.insert 0 v B) (fun j => Y j p) =
          value B (Function.update (fun j => X j p) 0 v) := by
      rw [value_insert]
      exact congrArg (value B) (by funext j; cases j using Fin.cases <;> simp [Y])
    rw [he] at H
    simp only [hu] at H
    unfold A at H
    rw [covAlong_insert hg ho hp hF Z (hX 0)] at H
    have ha (R S : Tensor (TangentSpace I p) 0 q) (w : Fin q → TangentSpace I p) :
        value (R + S) w = value R w + value S w := map_add _ _ _
    rw [ha, hi, hi, Function.update_eq_self] at H
    rw [Fin.sum_univ_succ]
    linarith

end Curvature.Optical
