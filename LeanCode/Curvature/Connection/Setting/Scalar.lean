import Curvature.Connection.Setting.Basic
import Curvature.Measure.Coarea.ConnectionIdentities.Gradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar calculus in full tangent coordinates

For `st:connection:setting` and `st:connection:entries`. Directional
derivatives use the entire tangent space at a face. Metric compatibility
will be applied to arbitrary vectors at a point without extending their
direction to a field.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f h : M → ℝ} {a p : M}

namespace SmoothScalar

theorem constant (r : ℝ) : SmoothScalar I (fun _ : M => r) :=
  fun _ _ _ => ⟨_, univ, isOpen_univ, mem_univ _, contDiffOn_const, fun _ _ _ => rfl⟩

theorem add (hf : SmoothScalar I f) (hh : SmoothScalar I h) :
    SmoothScalar I (fun p => f p + h p) := by
  intro p a hp
  obtain ⟨u,U,A⟩ := hf p a hp
  obtain ⟨v,V,B⟩ := hh p a hp
  refine ⟨fun y => u y + v y, U ∩ V, A.isOpen.inter B.isOpen, ⟨A.mem,B.mem⟩,
    (A.smooth.mono inter_subset_left).add (B.smooth.mono inter_subset_right),
    fun z hz hu => ?_⟩
  rw [A.agrees z hz hu.1, B.agrees z hz hu.2]

theorem sub (hf : SmoothScalar I f) (hh : SmoothScalar I h) :
    SmoothScalar I (fun p => f p - h p) := by
  intro p a hp
  obtain ⟨u,U,A⟩ := hf p a hp
  obtain ⟨v,V,B⟩ := hh p a hp
  refine ⟨fun y => u y - v y, U ∩ V, A.isOpen.inter B.isOpen, ⟨A.mem,B.mem⟩,
    (A.smooth.mono inter_subset_left).sub (B.smooth.mono inter_subset_right),
    fun z hz hu => ?_⟩
  rw [A.agrees z hz hu.1, B.agrees z hz hu.2]

theorem mul (hf : SmoothScalar I f) (hh : SmoothScalar I h) :
    SmoothScalar I (fun p => f p * h p) := by
  intro p a hp
  obtain ⟨u,U,A⟩ := hf p a hp
  obtain ⟨v,V,B⟩ := hh p a hp
  refine ⟨fun y => u y * v y, U ∩ V, A.isOpen.inter B.isOpen, ⟨A.mem,B.mem⟩,
    (A.smooth.mono inter_subset_left).mul (B.smooth.mono inter_subset_right),
    fun z hz hu => ?_⟩
  rw [A.agrees z hz hu.1, B.agrees z hz hu.2]

theorem neg (hf : SmoothScalar I f) : SmoothScalar I (fun p => -f p) := by
  simpa only [zero_sub] using (constant 0).sub hf

theorem sum {ι : Type*} {u : ι → M → ℝ} (s : Finset ι) (hu : ∀ i, SmoothScalar I (u i)) :
    SmoothScalar I (fun p => ∑ i ∈ s, u i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (constant (I := I) (M := M) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih

theorem unary (hf : SmoothScalar I f) {V : Set ℝ} (ho : IsOpen V) (hm : ∀ p, f p ∈ V)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ V) : SmoothScalar I (fun p => φ (f p)) := by
  intro p a hp
  obtain ⟨u,U,A⟩ := hf p a hp
  refine ⟨φ ∘ u, U ∩ u ⁻¹' V, A.smooth.continuousOn.isOpen_inter_preimage A.isOpen ho,
    ⟨A.mem,?_⟩, hφ.comp (A.smooth.mono inter_subset_left) inter_subset_right,
    fun z hz hu => congrArg φ (A.agrees z hz hu.1)⟩
  rw [mem_preimage, A.agrees _ hp A.mem]
  exact hm p

theorem log (hf : SmoothScalar I f) (hpos : ∀ p, 0 < f p) :
    SmoothScalar I (fun p => Real.log (f p)) :=
  hf.unary isOpen_Ioi hpos (contDiffOn_id.log fun _ hy => ne_of_gt hy)

variable [IsManifold I 1 M]

theorem directional (hf : SmoothScalar I f) {X : ∀ p : M, TangentSpace I p}
    (hX : SmoothField I X) : SmoothScalar I (fun p => mvfderiv I f p (X p)) := by
  intro p a hp
  obtain ⟨u,U,A⟩ := hf p a hp
  obtain ⟨Y,V,B⟩ := hX p a hp
  refine ⟨fun y => fderiv ℝ u y (Y y), U ∩ V, A.isOpen.inter B.isOpen, ⟨A.mem,B.mem⟩,
    ((A.smooth.fderiv_of_isOpen A.isOpen (by simp)).mono inter_subset_left).clm_apply
      (B.smooth.mono inter_subset_right), fun z hz hu => ?_⟩
  rw [A.deriv hz hu.1, ContinuousLinearMap.comp_apply, B.eval hz hu.2]

theorem log_deriv (hf : SmoothScalar I f) (p : M) (hpos : 0 < f p) (v : TangentSpace I p) :
    mvfderiv I (fun z => Real.log (f z)) p v = (f p)⁻¹ * mvfderiv I f p v := by
  have H := (Real.hasDerivAt_log hpos.ne').hasFDerivAt
  have he := mfderiv_comp_apply p H.differentiableAt.mdifferentiableAt
    (hf.mdifferentiable p) v
  rw [mfderiv_eq_fderiv, H.fderiv] at he
  exact he.trans (mul_comm (mvfderiv I f p v) (f p)⁻¹)

end SmoothScalar

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {g : BilinearField I M} {X Y : ∀ p : M, TangentSpace I p}

theorem ScalarRepresentative.pair {G : E → Chart.Form E} {V W : E → E}
    {U D F : Set E} (A : MetricRepresentative I g a p G U)
    (B : VectorRepresentative I X a p V D) (C : VectorRepresentative I Y a p W F) :
    ScalarRepresentative I (fun q => g q (X q) (Y q)) a p
      (fun y => G y (V y) (W y)) (U ∩ (D ∩ F)) := by
  refine ⟨A.metric.isOpen.inter (B.isOpen.inter C.isOpen), ⟨A.mem,B.mem,C.mem⟩,
    ((A.metric.smooth.mono inter_subset_left).clm_apply
      (B.smooth.mono fun _ hy => hy.2.1)).clm_apply (C.smooth.mono fun _ hy => hy.2.2),
    fun z hz hu => ?_⟩
  rw [B.eval hz hu.2.1, C.eval hz hu.2.2, A.eval hz hu.1]

theorem SmoothMetric.smooth_pair (hg : SmoothMetric I g)
    (hX : SmoothField I X) (hY : SmoothField I Y) :
    SmoothScalar I (fun q => g q (X q) (Y q)) := by
  intro p a hp
  obtain ⟨_,_,A⟩ := hg.local_extension p a hp
  obtain ⟨_,_,B⟩ := hX p a hp
  obtain ⟨_,_,C⟩ := hY p a hp
  exact ⟨_,_,ScalarRepresentative.pair A B C⟩

theorem SmoothMetric.pair_deriv (hg : SmoothMetric I g)
    (hX : SmoothField I X) (hY : SmoothField I Y) (p : M) (v : TangentSpace I p) :
    mvfderiv I (fun q => g q (X q) (Y q)) p v =
      g p (hg.vectorDerivative X p v) (Y p) + g p (X p) (hg.vectorDerivative Y p v) := by
  obtain ⟨_,A⟩ := hg.representative_spec p
  obtain ⟨_,_,B⟩ := hX p p A.source
  obtain ⟨_,_,C⟩ := hY p p A.source
  have R := ScalarRepresentative.pair A B C
  have hx := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hy := (C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt (by simp)
  rw [R.deriv A.source R.mem, ContinuousLinearMap.comp_apply,
    A.metric.vector_compatible A.mem _ hx hy, ← A.eval A.source A.mem,
    ← A.eval A.source A.mem (X p), SmoothMetric.vectorDerivative, SmoothMetric.vectorDerivative,
    B.vectorDerivativeInChart_apply A.source, C.vectorDerivativeInChart_apply A.source,
    (chartD_invertible I A.source).self_apply_inverse,
    (chartD_invertible I A.source).self_apply_inverse, B.eval A.source B.mem, C.eval A.source C.mem]

theorem SmoothMetric.smooth_lapse (hg : SmoothMetric I g) (ht : SmoothScalar I f)
    (htime : ∀ q, clockSquare I g f q < 0) : SmoothScalar I (lapse I g f) := by
  have h := Coarea.smooth_gradient hg ht
  apply (hg.smooth_pair h h).neg.unary isOpen_Ioi (fun q => neg_pos.mpr (htime q))
    (φ := fun u => (Real.sqrt u)⁻¹)
  apply isOpen_Ioi.contDiffOn_iff.mpr
  intro u hu
  exact (Real.contDiffAt_sqrt (ne_of_gt hu)).inv (Real.sqrt_pos.mpr hu).ne'

end Curvature
