import Curvature.Sequence.Bundle.Basic

/-!
# Smooth connections on open sets

The open-set rules in `st:sequence:bundle-setting` follow from
the bundled covariant derivative and its local regularity. Testing
the metric identity on smooth local sections suffices to make the
metric derivative tensor vanish at every point.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle
open Current

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
    {D : CovariantDerivative 𝓘(ℝ,E) A V}
    {O W : Set M} {X Y : Vector E M} {u v : ∀ p, V p}

local notation "I" => 𝓘(ℝ,E)
local notation "B" => ModelWithCorners.prod I 𝓘(ℝ,A)

omit [IsManifold I ∞ M] [VectorBundle ℝ A V] in
/-- Changing the representatives away from the smaller open set
does not change the restricted output. -/
theorem along_restrict (D : CovariantDerivative I A V)
    (hW : IsOpen W) (hsub : W ⊆ O)
    (hu : ContMDiffOn I B ∞ (T% u) O) (hv : ContMDiffOn I B ∞ (T% v) W)
    (he : ∀ q ∈ W, X q = Y q) (he' : ∀ q ∈ W, u q = v q) :
    ∀ q ∈ W, along D X u q = along D Y v q := by
  intro q hq
  have hn := hW.mem_nhds hq
  have h := along_congr D X (((hu.mono hsub).contMDiffAt hn).mdifferentiableAt (by simp))
    ((hv.contMDiffAt hn).mdifferentiableAt (by simp)) (eventually_of_mem hn he')
  exact h.trans (congrArg (D v q) (he q hq))

omit [VectorBundle ℝ A V] [IsManifold I ∞ M] in
theorem along_vector (D : CovariantDerivative I A V) (X Y : Vector E M) (f : M → ℝ)
    (u : ∀ p, V p) : along D (X + f • Y) u = along D X u + f • along D Y u := by
  funext p
  simp only [along,Pi.add_apply,Pi.smul_apply',map_add,map_smul]

omit [VectorBundle ℝ A V] [IsManifold I ∞ M] in
theorem along_section (D : CovariantDerivative I A V) (ho : IsOpen O)
    (hu : ContMDiffOn I B ∞ (T% u) O) (hv : ContMDiffOn I B ∞ (T% v) O)
    (X : Vector E M) (a : ℝ) (p : M) (hp : p ∈ O) :
    along D X (u + v) p = along D X u p + along D X v p ∧
    along D X (a • u) p = a • along D X u p := by
  have hu' := (hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have hv' := (hv.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  exact ⟨along_add D hu' hv' X,DFunLike.congr_fun
    (D.isCovariantDerivativeOnUniv.smul_const a hu') (X p)⟩

omit [VectorBundle ℝ A V] [IsManifold I ∞ M] in
theorem along_leibniz (D : CovariantDerivative I A V) (ho : IsOpen O)
    (hu : ContMDiffOn I B ∞ (T% u) O) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f O)
    (X : Vector E M) (p : M) (hp : p ∈ O) :
    along D X (f • u) p = mvfderiv I f p (X p) • u p + f p • along D X u p :=
  (along_smul D ((hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) X).trans (add_comm _ _)

theorem along_smooth (hd : SmoothConnection D) (ho : IsOpen O)
    (hX : ContMDiffOn I (I).tangent ∞ (T% X) O) (hu : ContMDiffOn I B ∞ (T% u) O) :
    ContMDiffOn I B ∞ (T% (along D X u)) O :=
  smooth_along D (hd _ ho) hu hX

variable [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V 𝓘(ℝ,E)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A V]

theorem metric_compatible_iff (D : CovariantDerivative I A V) :
    D.IsMetricCompatible ↔ ∀ O : Set M, IsOpen O →
      ∀ X : Vector E M, ContMDiffOn I (I).tangent ∞ (T% X) O →
      ∀ u v : ∀ p, V p, ContMDiffOn I B ∞ (T% u) O → ContMDiffOn I B ∞ (T% v) O →
      ∀ p ∈ O, mvfderiv I (fun q => inner ℝ (u q) (v q)) p (X p) =
        inner ℝ (along D X u p) (v p) + inner ℝ (u p) (along D X v p) := by
  constructor
  · intro hm O ho X _ u v hu hv p hp
    exact hm.mvfderiv_inner_eq X
      ((hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hv.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  intro hr
  unfold CovariantDerivative.IsMetricCompatible
  funext p
  ext u v w
  obtain ⟨U,hu,hU⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I A u
  obtain ⟨W,hv,hW⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I A v
  obtain ⟨S,hw,hS⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E w
  obtain ⟨O,hsub,ho,hp⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem hv hw))
  have h := hr O ho (FiberBundle.extend E w) (hS.mono (fun _ hx => (hsub hx).2.2))
    (FiberBundle.extend A u) (FiberBundle.extend A v) (hU.mono (fun _ hx => (hsub hx).1))
    (hW.mono (fun _ hx => (hsub hx).2.1)) p hp
  simp only [along,FiberBundle.extend_apply_self] at h
  rw [CovariantDerivative.derivMetricTensor_apply_eq_extend,h,add_sub_cancel_left,sub_self]
  rfl

end Curvature.Sequence.Bundle
