import Curvature.Geometry.FoliatedMetric.Second

/-!
# Smooth embedding of each leaf and pullback foliations

This completes the manifold construction in `st:geometry:normal-foliation`.
The pullback interpretation only needs the zero-shift identity on the
differential. In particular it applies to any diffeomorphism onto an open set.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

omit [NormedSpace ℝ E] [ChartedSpace E M] [TopologicalSpace M] in
theorem leaf_range (t : I) : range (fun x : M => (t,x)) = {q | q.1 = t} := by
  ext q
  exact ⟨by rintro ⟨x,rfl⟩; rfl,fun h => ⟨q.2,Prod.ext (Eq.symm h) rfl⟩⟩

theorem leaf_deriv_injective (t : I) (x : M) :
    Function.Injective (mfderiv S A (fun y => (t,y)) x) := by
  intro u v h
  rw [leaf_deriv,leaf_deriv] at h
  exact congrArg Prod.snd h

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem leaf_smoothEmbedding (t : I) : IsSmoothEmbedding S A ∞ (fun x : M => (t,x)) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) ?_,leaf_embedding t⟩
  intro x
  let χ := chartAt E x
  let c : ℝ × E := (t.val,0)
  let X := box t χ
  let ψ := X.trans (Homeomorph.subRight c).toOpenPartialHomeomorph
  have hχ := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hX : X ∈ maximalAtlas A ∞ (I × M) := box_atlas t hχ
  have hψ : ψ ∈ maximalAtlas A ∞ (I × M) := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    constructor
    · have hs : ψ.source ⊆ X.source := fun _ hx => hx.1
      exact ((contMDiffOn_of_mem_maximalAtlas hX).mono hs).sub_const c
    · have ht : ContMDiff A A ∞ (fun y => y + c) := contMDiff_iff_contDiff.mpr (by fun_prop)
      exact (contMDiffOn_symm_of_mem_maximalAtlas hX).comp ht.contMDiffOn (fun _ hy => hy.2)
  refine IsImmersionAtOfComplement.mk_of_continuousAt (leaf_embedding t).continuous.continuousAt
    (ContinuousLinearEquiv.prodComm ℝ E ℝ) χ ψ (mem_chart_source _ x)
    ⟨mem_chart_source (ℝ × E) (t,x),trivial⟩ hχ hψ ?_
  intro y hy
  change (t.val,χ (χ.symm y)) - c = ((0:ℝ),y)
  have hy' : y ∈ χ.target := by simpa [mfld_simps] using hy
  simp [c,χ.right_inv hy']

namespace Data

variable [FiniteDimensional ℝ E] (d : Data (E := E) I M)

theorem inv_lapse_smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ (fun q => (d.lapseValue q)⁻¹) :=
  d.lapse_smooth.inv₀ (fun q => (d.lapse_pos q).ne')

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    {Φ : I × M → N} {g : BilinearField J N}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_iff : inducedField A J Φ g = d.metric ↔
    ∀ (q : I × M) (u v : TangentSpace A q),
      let a : ℝ × TangentSpace S q.2 := u
      let b : ℝ × TangentSpace S q.2 := v
      g (Φ q) (mfderiv A J Φ q u) (mfderiv A J Φ q v) =
        -(d.n (q.1,q.2))^2 * a.1 * b.1 + d.h q.1 q.2 a.2 b.2 := by
  constructor
  · intro h q u v
    rw [← inducedField_apply,h]
    exact d.metric_apply q u v
  · intro h
    funext q
    ext u v
    rw [inducedField_apply,d.metric_apply]
    exact h q u v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_normal (h : inducedField A J Φ g = d.metric) (t : I) (x : M) :
    let q := (t,x)
    let L := mfderiv A J Φ q
    g (Φ q) (L (d.T q)) (L (d.T q)) = -1 ∧
    g (Φ q) (L (d.T q)) (L (timeField E q)) = -d.lapseValue q ∧
    ∀ u, g (Φ q) (L (d.T q)) (L (mfderiv S A (fun y => (t,y)) x u)) = 0 := by
  intro q L
  have he (u v) : g (Φ q) (L u) (L v) = d.metric q u v := by
    rw [← h]
    rfl
  simp only [he]
  exact ⟨d.unit q,d.normal_time q,d.orthogonal t x⟩

end Data
end Curvature.NormalFoliation
