import Curvature.Geometry.ObserverTensor

/-!
# Comparing positive observer forms

Part (3) of `sc:geometry:observer-norm`. Reflection of S in the
T-orthogonal hyperplane represents the Lorentz covector g(S,·) in the
positive T-form. Ordinary finite Cauchy–Schwarz then suffices.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Observer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LinearMap.BilinForm ℝ V}
    {b : Basis ι ℝ V} {t : ι} {S T : V}

theorem OrthoFrame.bilinear (hb : OrthoFrame g b) (x y : V) :
    g x y = ∑ i, b.repr x i * b.repr y i := by
  calc
    _ = g x (∑ i, b.repr y i • b i) := by rw [b.sum_repr]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, hb.coord, mul_comm]

theorem OrthoFrame.cauchy (hb : OrthoFrame g b) (x y : V) :
    g x y ^ 2 ≤ g x x * g y y := by
  rw [hb.bilinear x y, hb.squared x, hb.squared y]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem LorentzFrame.relative_time (hb : LorentzFrame g b t)
    (hs : g S S = -1) (ht : b t = T) (h : g S T < 0) : 1 ≤ -g S T := by
  subst T
  have hh := hb.ortho.cauchy S (b t)
  have he : g (b t) (b t) = -1 := by simpa using hb t t
  simp only [form_apply, he, hs] at hh
  nlinarith

theorem LorentzFrame.form_le (hb : LorentzFrame g b t)
    (hsym : ∀ x y, g x y = g y x) (hs : g S S = -1) (ht : b t = T) (x : V) :
    form g S x x ≤ (1 + 4 * (-g S T) ^ 2) * form g T x x := by
  subst T
  have ht : g (b t) (b t) = -1 := by simpa using hb t t
  let y := S + (2 * g S (b t)) • b t
  have hy (v : V) : form g (b t) v y = g v S := by
    simp only [y, form_apply, map_add, map_smul,
      smul_eq_mul, ht]
    ring
  have he : form g (b t) y y = 2 * g S (b t) ^ 2 - 1 := by
    rw [hy]
    simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hs, hsym (b t) S]
    ring
  have h := hb.ortho.cauchy x y
  rw [hy x, he] at h
  have hp : 0 ≤ form g (b t) x x := by
    rw [hb.ortho.squared]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : g x x ≤ form g (b t) x x := by
    rw [form_apply]
    nlinarith [sq_nonneg (g x (b t))]
  rw [form_apply g S]
  linarith

theorem LorentzFrame.comparison (hb : LorentzFrame g b t)
    (hsym : ∀ x y, g x y = g y x) (hs : g S S = -1) (ht : g T T = -1) (h : g S T < 0) :
    let a := -g S T
    1 ≤ a ∧ ∀ x, (1 + 4 * a^2)⁻¹ * form g T x x ≤ form g S x x ∧
      form g S x x ≤ (1 + 4 * a^2) * form g T x x := by
  obtain ⟨c, hc, hC⟩ := hb.adapt hsym ht
  obtain ⟨d, hd, hD⟩ := hb.adapt hsym hs
  refine ⟨hC.relative_time hs hc h, fun x => ⟨?_, hC.form_le hsym hs hc x⟩⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa only [hsym T S] using hD.form_le hsym ht hd x

end Curvature.Observer

namespace Curvature.IsLorentzian

open Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
    {g : BilinearField I M} {p : M} {S T : TangentSpace I p}

theorem observer_form_comparison (hg : IsLorentzian I g) (hs : g p S S = -1)
    (ht : g p T T = -1) (h : g p S T < 0) :
    let a := -g p S T
    1 ≤ a ∧ ∀ x, (1 + 4 * a^2)⁻¹ * form (g p).toBilinForm T x x ≤
      form (g p).toBilinForm S x x ∧ form (g p).toBilinForm S x x ≤
      (1 + 4 * a^2) * form (g p).toBilinForm T x x := by
  obtain ⟨_, hb⟩ := hg.frame p
  exact hb.comparison (hg.symm p) hs ht h

end Curvature.IsLorentzian
