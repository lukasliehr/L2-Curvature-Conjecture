import Curvature.Geometry.RicciFrames

/-!
# Metric traces with values in a vector space

For the wave operator of `st:fm064-1:slab-calculus`. The trace `Σ g^{ab} H_{ab}` of a bilinear map
with real or complex values does not depend on the basis, and it is preserved by an isometry.
-/

open Module Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.SlabCalculus

open Chart (Form gram gram_apply gram_det_ne_zero IsMetricOn)

variable {V V' F F' ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {B : Form V}

/-- The metric trace `Σ_{a,b} g^{ab} H_{ab}` in a basis. -/
def metricTrace (B : Form V) (b : Basis ι ℝ V) (H : V →L[ℝ] V →L[ℝ] F) : F :=
  ∑ a, ∑ c, (gram B b)⁻¹ a c • H (b a) (b c)

section Basis

variable (hB : B.IsInvertible) (hs : ∀ X Y, B X Y = B Y X)
include hB hs

omit hB in
theorem gram_inverse_symm (b : Basis ι ℝ V) (a c : ι) :
    (gram B b)⁻¹ a c = (gram B b)⁻¹ c a := by
  have h : (gram B b).IsSymm := .ext fun i j => by rw [gram_apply,gram_apply,hs]
  exact congrFun (congrFun h.inv a) c |>.symm

variable [FiniteDimensional ℝ V]

/-- Raising an index with the inverse matrix. -/
theorem repr_inverse (b : Basis ι ℝ V) (α : V →L[ℝ] ℝ) (i : ι) :
    b.repr (B.inverse α) i = ∑ k, (gram B b)⁻¹ i k * α (b k) := by
  have hm : IsMetricOn (fun _ : V => B) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ => hs,fun _ _ => hB⟩
  have h := hm.coord_inverse_gram (mem_univ (0:V)) b (B.inverse α) i
  rwa [hB.self_apply_inverse] at h

theorem metricTrace_eq (b : Basis ι ℝ V) (H : V →L[ℝ] V →L[ℝ] F) : metricTrace B b H =
    ∑ a, H (b a) (B.inverse (b.coord a).toContinuousLinearMap) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← b.sum_repr (B.inverse (b.coord a).toContinuousLinearMap),map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul,repr_inverse hB hs,Finset.sum_eq_single a]
  · rw [gram_inverse_symm hs b a c]
    simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The trace does not depend on the basis. -/
theorem metricTrace_basis (b : Basis ι ℝ V) (b' : Basis κ ℝ V) (H : V →L[ℝ] V →L[ℝ] F) :
    metricTrace B b H = metricTrace B b' H := by
  rw [metricTrace_eq hB hs,metricTrace_eq hB hs]
  have h (a : ι) : H (b a) (B.inverse (b.coord a).toContinuousLinearMap) =
      ∑ c, H (b' c) (B.inverse (b'.repr (b a) c • (b.coord a).toContinuousLinearMap)) := by
    conv_lhs => rw [← b'.sum_repr (b a)]
    simp only [map_sum,map_smul,sum_apply,smul_apply]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← map_sum,← map_sum]
  refine congrArg (fun α : V →L[ℝ] ℝ => H (b' c) (B.inverse α)) ?_
  ext X
  conv_rhs => rw [← b.sum_repr X]
  simp only [sum_apply,smul_apply,smul_eq_mul,LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply,map_sum,map_smul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end Basis

/-- The trace is preserved by a linear isomorphism carrying one form to the other. -/
theorem metricTrace_map (e : V ≃L[ℝ] V') {B' : Form V'} (he : ∀ X Y, B X Y = B' (e X) (e Y))
    {H : V →L[ℝ] V →L[ℝ] F} {H' : V' →L[ℝ] V' →L[ℝ] F} (hH : ∀ X Y, H X Y = H' (e X) (e Y))
    (b : Basis ι ℝ V) : metricTrace B b H = metricTrace B' (b.map e.toLinearEquiv) H' := by
  have hg : gram B b = gram B' (b.map e.toLinearEquiv) := by
    ext i j
    rw [gram_apply,gram_apply,he]
    rfl
  rw [metricTrace,metricTrace,hg]
  simp only [hH]
  rfl

/-- Continuous linear maps of the values commute with the trace. -/
theorem metricTrace_linear (P : F →L[ℝ] F') (b : Basis ι ℝ V) (H : V →L[ℝ] V →L[ℝ] F)
    (H' : V →L[ℝ] V →L[ℝ] F') (h : ∀ X Y, H' X Y = P (H X Y)) :
    metricTrace B b H' = P (metricTrace B b H) := by
  simp only [metricTrace,map_sum,map_smul,h]

end Curvature.Optical.SlabCalculus
