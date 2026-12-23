import Curvature.Introduction.Development.Basic
import Curvature.Terminal.ShiftedMetric.Product

/-!
# The metric in shifted normal labels

**Lemma** `st:fd203-1:shifted-metric`. Translate the clock interval by `a`
and relabel the leaves by a diffeomorphism `f`. The normal product becomes
the diffeomorphism `F(v,x) = X(v-a,f(x))` of `(a+J) × S` onto the
spacetime, with `t ∘ F = v-a` and `dF(∂_v) = nT`. The pulled back metric
is `-N² dv ⊗ dv + G(v)`, where `G(v)` is the pullback of the leaf metric.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal

open Harmonic (X)
open Time (halfModel)
open Temporal (Leaf Space Parametrization SmoothInverse inclusion)
open ShiftedMetric
attribute [local instance] Time.Domain.charts Time.Domain.manifold
local notation "S₃" => 𝓘(ℝ,X)

namespace ShiftedMetric

variable {E H M N L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [TopologicalSpace L] [ChartedSpace X L]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [IsManifold S₃ ∞ N]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}
    (P : Parametrization I g J t F) (hP : NormalLapse.Product (V := X) I g J t F)
    (hQ : SmoothInverse I t P.label) (a : ℝ) (f : L ≃ₘ^∞⟮S₃,S₃⟯ N)

/-- The diffeomorphism `F(v,x) = X(v-a,f(x))` of `(a+J) × L` onto the spacetime. -/
def shifted : (translate J a × L) ≃ₘ^∞⟮model,I⟯ M :=
  ((shift J a).prodCongr f).trans (diffeomorphism P hP hQ)

omit [IsManifold I ∞ M] in
theorem shifted_apply (q : translate J a × L) :
    shifted P hP hQ a f q = F (q.1.val-a,f q.2) := rfl

omit [IsManifold I ∞ M] in
theorem shifted_clock (q : translate J a × L) : t (shifted P hP hQ a f q) = q.1.val - a :=
  P.level _ q.1.property _

omit [IsManifold I ∞ M] in
theorem shifted_deriv (q : translate J a × L) (c : TangentSpace halfModel q.1)
    (u : TangentSpace S₃ q.2) :
    mfderiv model I (shifted P hP hQ a f) q (c,u) =
      mfderiv model I (forward F) (shift J a q.1,f q.2)
        (mfderiv halfModel halfModel (shift J a) q.1 c,mfderiv S₃ S₃ f q.2 u) := by
  have h₁ := ((shift J a).contMDiff.mdifferentiable (by simp) q.1).hasMFDerivAt
  have h₂ := (f.contMDiff.mdifferentiable (by simp) q.2).hasMFDerivAt
  have h₃ := (forward_smooth hP).mdifferentiable (by simp) (shift J a q.1,f q.2)
  have h := h₃.hasMFDerivAt.comp q (h₁.prodMap h₂)
  exact DFunLike.congr_fun h.mfderiv (c,u)

/-- The real time tangent is sent to `nT`, also at an included end. -/
theorem shifted_time (q : translate J a × L) :
    mfderiv model I (shifted P hP hQ a f) q (timeVector q.1,(0 : TangentSpace S₃ q.2)) =
      lapse I g t (shifted P hP hQ a f q) • normal I g t (shifted P hP hQ a f q) := by
  rw [shifted_deriv,map_zero]
  have h := forward_deriv hP (shift J a q.1,f q.2)
    (mfderiv halfModel halfModel (shift J a) q.1 (timeVector q.1)) (0 : TangentSpace S₃ (f q.2))
  rw [dv_shift,dv_timeVector,one_smul,map_zero,add_zero] at h
  exact h

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]
    (h : Space I g J t)

/-- The corestriction `F_v` to the leaf at `v-a`. -/
def shiftedLeaf (v : translate J a) : L ≃ₘ^∞⟮S₃,S₃⟯ Leaf J t (shift J a v) :=
  f.trans (P.diffeo h (shift J a v))

/-- The metric `G(v) = F_v^* g_{v-a}`, the pullback of the induced metric of the leaf. -/
def shiftedForm (v : translate J a) : BilinearField S₃ L :=
  inducedField S₃ S₃ (shiftedLeaf P a f h v)
    (inducedField S₃ I (inclusion J t (shift J a v)) g)

omit [IsManifold I ∞ M] in
theorem shiftedLeaf_val (v : translate J a) (x : L) :
    (shiftedLeaf P a f h v x).val = shifted P hP hQ a f (v,x) := rfl

omit [IsManifold I ∞ M] in
theorem shiftedForm_apply (v : translate J a) (x : L) (u u' : TangentSpace S₃ x) :
    shiftedForm P a f h v x u u' = inducedField S₃ I (NormalLapse.leaf F (shift J a v)) g (f x)
      (mfderiv S₃ S₃ f x u) (mfderiv S₃ S₃ f x u') := by
  have hd (w : TangentSpace S₃ x) :
      mfderiv S₃ I (inclusion J t (shift J a v)) (shiftedLeaf P a f h v x)
        (mfderiv S₃ S₃ (shiftedLeaf P a f h v) x w) =
      mfderiv S₃ I (NormalLapse.leaf F (shift J a v)) (f x) (mfderiv S₃ S₃ f x w) := by
    have h₁ := mfderiv_comp x ((P.map_smooth h (shift J a v)).mdifferentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x)
    have h₂ := DFunLike.congr_fun (P.tangent h (shift J a v) (f x)) (mfderiv S₃ S₃ f x w)
    exact (congrArg _ (DFunLike.congr_fun h₁ w)).trans h₂.symm
  exact congrArg₂ (fun y z : TangentSpace I (F ((shift J a v).val,f x)) =>
    g (F ((shift J a v).val,f x)) y z) (hd u) (hd u')

/-- The pulled back metric is `-N² dv ⊗ dv + G(v)`. -/
theorem shifted_form (q : translate J a × L) (c c' : TangentSpace halfModel q.1)
    (u u' : TangentSpace S₃ q.2) :
    inducedField model I (shifted P hP hQ a f) g q (c,u) (c',u') =
      -(lapse I g t (shifted P hP hQ a f q))^2 * (dv q.1 c * dv q.1 c') +
        shiftedForm P a f h q.1 q.2 u u' := by
  rw [inducedField_apply,shifted_deriv,shifted_deriv,shiftedForm_apply]
  have H := forward_metric hP (shift J a q.1,f q.2)
    (mfderiv halfModel halfModel (shift J a) q.1 c)
    (mfderiv halfModel halfModel (shift J a) q.1 c') (mfderiv S₃ S₃ f q.2 u)
    (mfderiv S₃ S₃ f q.2 u')
  rw [dv_shift,dv_shift] at H
  exact H

end ShiftedMetric

variable {D : MaximalData} {E H M L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace L] [ChartedSpace X L]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {g : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]

/-- **Lemma** `st:fd203-1:shifted-metric`. For a smooth normalized maximal development with
normal product `X`, a real number `a` and a diffeomorphism `f` onto the initial manifold, the
map `F(v,x) = X(v-a,f(x))` is a diffeomorphism of `(a+J) × L` onto the spacetime. It satisfies
`t ∘ F = v-a`, `dF(∂_v) = nT` and `F^*g = -N² dv ⊗ dv + G(v)` with `N = n ∘ F > 0`, where
`G(v)` is the pullback of the leaf metric at `v-a` by the leaf corestriction of `F(v,·)`. -/
theorem shifted_metric (d : Development D I J g t ι F) (hd : d.Smooth) (a : ℝ)
    (f : L ≃ₘ^∞⟮S₃,S₃⟯ D.M) :
    ∃ Φ : (translate J.toDomain a × L) ≃ₘ^∞⟮model,I⟯ M,
      (∀ q, Φ q = F (q.1.val-a,f q.2)) ∧
      (∀ v x, (shiftedLeaf d.product a f d.space v x).val = Φ (v,x)) ∧
      (∀ q, t (Φ q) = q.1.val-a) ∧
      (∀ q, mfderiv model I Φ q (timeVector q.1,(0 : TangentSpace S₃ q.2)) =
        lapse I g t (Φ q) • normal I g t (Φ q)) ∧
      (∀ q, 0 < lapse I g t (Φ q)) ∧
      ∀ (q : translate J.toDomain a × L) (c c' : TangentSpace halfModel q.1)
        (u u' : TangentSpace S₃ q.2),
        inducedField model I Φ g q (c,u) (c',u') =
          -(lapse I g t (Φ q))^2 * (dv q.1 c * dv q.1 c') +
            shiftedForm d.product a f d.space q.1 q.2 u u' := by
  obtain ⟨hP,hQ⟩ := d.product.smooth_representatives d.space hd d.cauchy
  exact ⟨shifted d.product hP hQ a f,shifted_apply d.product hP hQ a f,
    shiftedLeaf_val d.product hP hQ a f d.space,shifted_clock d.product hP hQ a f,
    shifted_time d.product hP hQ a f,fun _ => lapse_pos (hP.timelike _),
    shifted_form d.product hP hQ a f d.space⟩

end Curvature.Terminal
