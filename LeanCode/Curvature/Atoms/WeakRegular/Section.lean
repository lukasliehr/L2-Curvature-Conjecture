import Curvature.Atoms.WeakRegular.Face

/-!
# The adapted basis and section trace

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). The generator
and any two orthonormal section vectors form an orthonormal basis for
the auxiliary face metric. The clock normal, section normal and those
same two vectors give an observer-orthonormal spacetime basis.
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
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

private theorem cons_ortho {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (k : LinearMap.BilinForm ℝ V) (u : V) (w : Fin n → V)
    (hs : ∀ x y, k x y = k y x) (hu : k u u = 1) (hw : ∀ i, k u (w i) = 0)
    (he : ∀ i j, k (w i) (w j) = if i = j then 1 else 0) :
    ∀ i j, k (Fin.cons (α := fun _ => V) u w i) (Fin.cons (α := fun _ => V) u w j) = if i = j then 1 else 0 := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simpa only [Fin.cons_zero,if_pos] using hu
  · simp [hw,Ne.symm (Fin.succ_ne_zero _)]
  · simp [hs _ u,hw]
  · simp [he]

variable (s : ℝ)
local notation "P" => Section (t ∘ j) s
local notation "ι" => (Subtype.val : P → M)
local notation "D" => mfderiv S A ι
local notation "d" => mfderiv S J (j ∘ ι)
local notation "γ" => inducedField S J (j ∘ ι) g

include h

theorem section_orthogonal (p : P) :
    letI := (h.charts s).charted
    ∀ v : TangentSpace S p,
      g (j p.val) (normal J g t (j p.val)) (d p v) = 0 ∧
      g (j p.val) (h.Nfield p.val) (d p v) = 0 := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  intro v
  have hn : g (j p.val) (normal J g t (j p.val)) (d p v) = 0 := h.metric.toSmoothMetric.normal_orthogonal
    (level_tangent_in_kernel h.clock ((h.section_smooth s).mdifferentiable (by simp) p)
      (fun q => q.property) v)
  refine ⟨hn,?_⟩
  rw [Nfield,map_sub (g _),sub_apply,hn,sub_zero,
    mfderiv_comp _ (h.smooth.mdifferentiable (by simp) _)
      ((h.charts s).smooth.mdifferentiable (by simp) p)]
  exact h.orthogonal _ _

theorem face_section (p : P) : letI := (h.charts s).charted
    (∀ v : TangentSpace S p, h.faceMetric p.val (h.generator p.val) (D p v) = 0) ∧
    ∀ u v : TangentSpace S p, h.faceMetric p.val (D p u) (D p v) = γ p u v := by
  letI := (h.charts s).charted
  have hd (v : TangentSpace S p) : d p v = mfderiv A J j p.val (D p v) := by
    rw [mfderiv_comp _ (h.smooth.mdifferentiable (by simp) _)
      ((h.charts s).smooth.mdifferentiable (by simp) p)]
    rfl
  have ht (v : TangentSpace S p) :
      g (j p.val) (mfderiv A J j p.val (D p v)) (normal J g t (j p.val)) = 0 := by
    rw [← hd,h.metric.symm]
    exact (h.section_orthogonal s p v).1
  constructor
  · intro v
    rw [h.faceMetric_apply,h.d_generator,h.orthogonal,ht,mul_zero,add_zero]
  · intro u v
    rw [h.faceMetric_apply,ht,zero_mul,add_zero,inducedField_apply,hd,hd]
    rfl

theorem trace_section (p : P) (Q : LinearMap.BilinForm ℝ (TangentSpace A p.val)) :
    letI := (h.charts s).charted
    ∀ b : Basis (Fin 2) ℝ (TangentSpace S p), OrthoFrame (γ p).toBilinForm b →
      h.faceTrace p.val Q = Q (h.generator p.val) (h.generator p.val) +
        ∑ i, Q (D p (b i)) (D p (b i)) := by
  letI := (h.charts s).charted
  letI := tangent_finite A p.val
  intro e he
  have hu : h.faceMetric p.val (h.generator p.val) (h.generator p.val) = 1 := by
    rw [h.faceMetric_apply,h.d_generator,(h.nullVector _).2,h.pairing]
    norm_num
  have hb := cons_ortho (h.faceMetric p.val) (h.generator p.val) (fun i => D p (e i))
    (h.faceMetric_symm _) hu (fun i => (h.face_section s p).1 _)
    (fun i j => ((h.face_section s p).2 _ _).trans (he i j))
  obtain ⟨b,hbe,hb'⟩ := FaceTrace.ortho_basis
    ((tangent_finrank p.val).trans (by simp)) hb
  rw [h.faceTrace_eq _ _ hb',Fin.sum_univ_succ]
  simp only [hbe,Fin.cons_zero,Fin.cons_succ]

theorem adapted_observer (p : P) : letI := (h.charts s).charted
    ∀ b : Basis (Fin 2) ℝ (TangentSpace S p), OrthoFrame (γ p).toBilinForm b →
      ∃ e : Basis (Fin 4) ℝ (TangentSpace J (j p.val)),
        e 0 = normal J g t (j p.val) ∧ e 1 = h.Nfield p.val ∧
        (∀ i : Fin 2, e i.succ.succ = d p (b i)) ∧ OrthoFrame (h.observer p.val) e := by
  letI := (h.charts s).charted
  letI := tangent_finite J (j p.val)
  intro e he
  let U := normal J g t (j p.val)
  let V := h.Nfield p.val
  let W (i : Fin 2) := d p (e i)
  let k := h.observer p.val
  have hs : ∀ x y, k x y = k y x :=
    Observer.form_symm (g := (g (j p.val)).toBilinForm) (h.metric.symm _) _
  have hu : g (j p.val) U U = -1 := normal_unit (h.timelike _)
  have hv : g (j p.val) V V = 1 := (h.normal_field _).2.1
  have huv : g (j p.val) V U = 0 := (h.metric.symm _ _ _).trans (h.normal_field _).1
  have hw (i) : g (j p.val) (W i) U = 0 :=
    (h.metric.symm _ _ _).trans (h.section_orthogonal s p _).1
  have hw' (i) : g (j p.val) V (W i) = 0 := (h.section_orthogonal s p _).2
  have ho (x y) : k x y = g (j p.val) x y + 2 * g (j p.val) x U * g (j p.val) y U :=
    h.observer_apply _ _ _
  have hwv := cons_ortho k V W hs (by rw [ho,hv,huv]; norm_num)
    (fun i => by rw [ho,hw',hw]; ring)
    (fun i j => by rw [ho,hw,mul_zero,zero_mul,add_zero]; exact he i j)
  have htu : ∀ i, k U (Fin.cons (α := fun _ => TangentSpace J (j p.val)) V W i) = 0 := by
    intro i
    rw [hs,ho]
    cases i using Fin.cases <;> simp [huv,hw]
  have hh := cons_ortho k U (Fin.cons (α := fun _ => TangentSpace J (j p.val)) V W) hs (by rw [ho,hu]; norm_num) htu hwv
  obtain ⟨b,hb,hb'⟩ := FaceTrace.ortho_basis
    ((tangent_finrank (j p.val)).trans (by simp [h.dim])) hh
  exact ⟨b,hb 0,hb 1,fun i => hb i.succ.succ,hb'⟩

end Curvature.Atoms.NullFace
