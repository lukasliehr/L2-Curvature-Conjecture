import Curvature.Geometry.NormalEvolution.Regularity
import Curvature.Geometry.NormalEvolution.Frame

/-!
# Evolution of the frame and induced metric

For `st:fd010-1:normal-second-form`, differentiate the unit and
orthogonality identities along parameter lines. The spatial and time
derivatives of the normal are tangent, so the same coordinate
decomposition recovers both of them.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalEvolution.Data

open AlongMap

variable {d : ℕ} {O : Set (Param d)} {x : Param d}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {X : Param d → M} {T : Field E X} {n : Param d → ℝ}
    (h : Data g O X T n) (hg : SmoothMetric 𝓘(ℝ,E) g)

include h hg

theorem tangent_time (hx : x ∈ O) (i : Fin d) :
    D hg (time d) (tangent E X i) x =
      part (space i) n x • T x + n x • D hg (space i) T x :=
  (torsion hg h.isOpen h.joint (h.mixed_time i) hx).trans (h.D_speed hg hx i)

private theorem constant_pair {a : Param d} {V W : Field E X} {c : ℝ}
    (hv : Regular O a V) (hw : Regular O a W) (hc : ∀ y ∈ O, g (X y) (V y) (W y) = c)
    (hx : x ∈ O) :
    g (X x) (D hg a V x) (W x) + g (X x) (V x) (D hg a W x) = 0 := by
  have hd : HasLineDerivAt ℝ (fun _ : Param d => c) 0 x a := hasDerivAt_const _ _
  exact (metric_pairing hg h.isOpen h.joint hv hw hx).unique
    (hd.congr_of_eventuallyEq ((h.isOpen.eventually_mem hx).mono hc))

theorem normal_orthogonal (hx : x ∈ O) (a : Param d) : g (X x) (D hg a T x) (T x) = 0 := by
  have he := h.constant_pair hg (h.regular a) (h.regular a) h.unit hx
  rw [hg.symm _ (T x)] at he
  linarith

theorem second_eq (hx : x ∈ O) (i j : Fin d) :
    second hg T x i j = g (X x) (T x) (D hg (space i) (tangent E X j) x) := by
  have he := h.constant_pair hg (h.regular (space i))
    (velocity_regular h.isOpen h.joint (h.mixed_space i j))
      (fun y hy => h.orthogonal y hy j) hx
  change -g (X x) (D hg (space i) T x) (tangent E X j x) = _
  exact (neg_eq_iff_add_eq_zero.mpr he)

theorem second_symm (hx : x ∈ O) : (second hg T x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [h.second_eq hg hx,h.second_eq hg hx]
  exact congrArg (g (X x) (T x)) (torsion hg h.isOpen h.joint (h.mixed_space j i) hx)

theorem normal_speed_pair (hx : x ∈ O) (i : Fin d) :
    g (X x) (D hg (time d) T x) (tangent E X i x) = part (space i) n x := by
  have he := h.constant_pair hg (h.regular (time d))
    (velocity_regular h.isOpen h.joint (h.mixed_time i))
      (fun y hy => h.orthogonal y hy i) hx
  change g (X x) (D hg (time d) T x) (tangent E X i x) +
    g (X x) (T x) (D hg (time d) (tangent E X i) x) = 0 at he
  rw [h.tangent_time hg hx, map_add, map_smul, map_smul, hg.symm _ (T x) (D _ _ _ _),
    h.normal_orthogonal hg hx, h.unit x hx, smul_eq_mul, smul_eq_mul] at he
  linarith

theorem normal_time (hx : x ∈ O) :
    D hg (time d) T x = ∑ i, ∑ j,
      ((metric g X x)⁻¹ i j * part (space i) n x) • tangent E X j x := by
  have he := frame_decomposition (v := fun i => tangent E X i x)
    hg h.dimension (h.unit x hx) (h.orthogonal x hx) (h.spacelike x hx)
    (fun _ _ => rfl) _ (h.normal_orthogonal hg hx (time d))
  simpa only [h.normal_speed_pair hg hx] using he

theorem normal_space (hx : x ∈ O) (i : Fin d) :
    D hg (space i) T x = -∑ a, ∑ b,
      ((metric g X x)⁻¹ a b * second hg T x i a) • tangent E X b x := by
  have he := frame_decomposition (v := fun j => tangent E X j x)
    hg h.dimension (h.unit x hx) (h.orthogonal x hx) (h.spacelike x hx)
    (fun _ _ => rfl) _ (h.normal_orthogonal hg hx (space i))
  simpa only [second,Matrix.of_apply,mul_neg,neg_smul,Finset.sum_neg_distrib,neg_neg] using he

theorem tangent_time_pair (hx : x ∈ O) (i j : Fin d) :
    g (X x) (D hg (time d) (tangent E X i) x) (tangent E X j x) =
      -(n x * second hg T x i j) := by
  rw [h.tangent_time hg hx, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
    h.orthogonal x hx, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  simp only [second,Matrix.of_apply,mul_neg,neg_neg]

theorem metric_time (hx : x ∈ O) (i j : Fin d) :
    HasLineDerivAt ℝ (fun y => metric g X y i j) (-2*n x * second hg T x i j) x (time d) := by
  have h₁ := metric_pairing hg h.isOpen h.joint
    (velocity_regular h.isOpen h.joint (h.mixed_time i))
    (velocity_regular h.isOpen h.joint (h.mixed_time j)) hx
  have he : -2*n x * second hg T x i j =
      g (X x) (D hg (time d) (tangent E X i) x) (tangent E X j x) +
      g (X x) (tangent E X i x) (D hg (time d) (tangent E X j) x) := by
    rw [hg.symm _ (tangent E X i x),h.tangent_time_pair hg hx,h.tangent_time_pair hg hx,
      (h.second_symm hg hx).apply i j]
    ring
  rw [he]
  exact h₁

end Curvature.NormalEvolution.Data
