import Curvature.Atoms.WeakRegular.Trace

/-!
# The clock normal and an auxiliary metric on the null face

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). On the
face add the square of the clock-normal covector to the restricted
spacetime form. The normalized generator now has length one and
its orthogonal complement is the section plane. The metric on the
*output* of the ambient derivative is the ordinary observer metric.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)

/-- The spacelike normal to a section, in the ambient fibre. -/
def Nfield : Along J j := fun p => h.L p - normal J g t (j p)

/-- The observer metric on ambient outputs. -/
def observer (_h : NullFace J g t a b j) (p : M) : LinearMap.BilinForm ℝ (TangentSpace J (j p)) :=
  Observer.form (g (j p)).toBilinForm (normal J g t (j p))

/-- The extra square makes the lifted generator a unit vector. -/
def faceMetric (_h : NullFace J g t a b j) (p : M) : LinearMap.BilinForm ℝ (TangentSpace A p) :=
  let D := (mfderiv A J j p).toLinearMap
  let k := (g (j p)).toBilinForm
  let ℓ := (k.flip (normal J g t (j p))).comp D
  k.comp D D + ℓ.smulRight ℓ

include h

theorem observer_apply (p : M) (u v : TangentSpace J (j p)) :
    h.observer p u v = g (j p) u v +
      2 * g (j p) u (normal J g t (j p)) * g (j p) v (normal J g t (j p)) :=
  Observer.form_apply _ _ _ _

theorem observer_L (p : M) : h.observer p (h.L p) (h.L p) = 2 := by
  rw [h.observer_apply,(h.nullVector p).2,h.pairing]
  norm_num

variable [IsManifold J ∞ N] in
theorem normal_field (p : M) :
    g (j p) (normal J g t (j p)) (h.Nfield p) = 0 ∧
    g (j p) (h.Nfield p) (h.Nfield p) = 1 ∧
    mvfderiv J t (j p) (h.Nfield p) = 0 := by
  have ht := normal_unit (h.timelike (j p))
  have hl := (h.metric.symm (j p) _ _).trans (h.pairing p)
  have he : g (j p) (normal J g t (j p)) (h.Nfield p) = 0 := by
    rw [Nfield,map_sub,hl,ht,sub_self]
  refine ⟨he,?_,?_⟩
  · rw [Nfield,map_sub (g _),sub_apply,map_sub,map_sub,(h.nullVector p).2,h.pairing,hl,ht]
    norm_num
  · rw [normal,map_smul (g _),smul_apply,smul_eq_mul,h.metric.toSmoothMetric.gradient_pairing] at he
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (lapse_pos (h.timelike _)).ne')

theorem faceMetric_apply (p : M) (u v : TangentSpace A p) :
    h.faceMetric p u v = g (j p) (mfderiv A J j p u) (mfderiv A J j p v) +
      g (j p) (mfderiv A J j p u) (normal J g t (j p)) *
      g (j p) (mfderiv A J j p v) (normal J g t (j p)) := rfl

theorem faceMetric_symm (p : M) (u v : TangentSpace A p) :
    h.faceMetric p u v = h.faceMetric p v u := by
  rw [h.faceMetric_apply,h.faceMetric_apply,h.metric.symm _ _ (mfderiv A J j p v),mul_comm]

theorem faceMetric_pos (p : M) (u : TangentSpace A p) (hu : u ≠ 0) :
    0 < h.faceMetric p u u := by
  let w := mfderiv A J j p u
  let T := normal J g t (j p)
  let r := g (j p) w T
  have hw : w ≠ 0 := (map_ne_zero_iff _ (h.immersion p)).mpr hu
  have ht : g (j p) T T = -1 := normal_unit (h.timelike _)
  have hs : w + r • T ≠ 0 := by
    intro he
    have hh := congrArg (g (j p) (h.L p)) he
    rw [map_add,map_smul,smul_eq_mul,show g (j p) (h.L p) w = 0 from h.orthogonal p u,
      show g (j p) (h.L p) T = -1 from h.pairing p,map_zero,zero_add,mul_neg_one,neg_eq_zero] at hh
    exact hw (by simpa [hh] using he)
  have hh := h.metric.observer_positive ht hs
  rw [Observer.form_apply] at hh
  change 0 < g (j p) (w + r • T) (w + r • T) +
    2 * g (j p) (w + r • T) T * g (j p) (w + r • T) T at hh
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ht,h.metric.symm _ T w] at hh
  change 0 < g (j p) w w + r * r
  dsimp only [r] at hh ⊢
  linarith

variable [IsManifold (𝓡∂ 3) ∞ M]

theorem faceMetric_frame (p : M) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace A p), OrthoFrame (h.faceMetric p) b := by
  letI := tangent_finite A p
  exact exists_ortho_frame (h.faceMetric_symm p) (h.faceMetric_pos p)
    ((tangent_finrank p).trans (by simp))

/-- Intrinsic trace in the auxiliary positive metric. -/
def faceTrace (p : M) (L : LinearMap.BilinForm ℝ (TangentSpace A p)) : ℝ :=
  ∑ i, L ((h.faceMetric_frame p).choose i) ((h.faceMetric_frame p).choose i)

theorem faceTrace_eq (p : M) (L : LinearMap.BilinForm ℝ (TangentSpace A p))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (TangentSpace A p)}
    (hb : OrthoFrame (h.faceMetric p) b) :
    h.faceTrace p L = ∑ i, L (b i) (b i) :=
  Current.sum_diagonal (h.faceMetric_frame p).choose_spec hb L

end Curvature.Atoms.NullFace
