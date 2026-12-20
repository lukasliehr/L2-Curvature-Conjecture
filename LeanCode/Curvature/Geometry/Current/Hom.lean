import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Abel

/-!
# Induced covariant derivative on a Hom bundle

For two connections the difference `D' (F σ) - F (D σ)` is tensorial in
the section `σ`. In particular it acts on arbitrary vectors in the fibre.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Current

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V W : M → Type*} [TopologicalSpace (TotalSpace A V)] [TopologicalSpace (TotalSpace B W)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle A V] [FiberBundle B W] [VectorBundle ℝ A V] [VectorBundle ℝ B W]
    {p : M} {U : Set M}

/-- Differentiate a section in one tangent direction. -/
def along (D : CovariantDerivative I A V) (X : ∀ q : M, TangentSpace I q)
    (s : ∀ q, V q) (q : M) : V q := D s q (X q)

/-- Apply a bundle morphism to a section. -/
def imageSection (F : ∀ q, V q →L[ℝ] W q) (s : ∀ q, V q) (q : M) : W q := F q (s q)

variable (D : CovariantDerivative I A V) (D' : CovariantDerivative I B W)
    (F : ∀ q, V q →L[ℝ] W q)

/-- The Hom derivative on test sections. -/
def diffHom (X : ∀ q : M, TangentSpace I q) (s : ∀ q, V q) : ∀ q, W q :=
  along D' X (imageSection F s) - imageSection F (along D X s)

set_option backward.isDefEq.respectTransparency false in
theorem mdiff_imageSection
    (hF : MDifferentiableAt I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) p)
    {s : ∀ q, V q} (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, B)) (T% (imageSection F s)) p :=
  MDifferentiableAt.clm_bundle_apply (b := id) (ϕ := F) (v := s) hF hs

set_option backward.isDefEq.respectTransparency false in
theorem smooth_imageSection
    (hF : ContMDiffOn I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) U)
    {s : ∀ q, V q} (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, B)) ∞ (T% (imageSection F s)) U :=
  ContMDiffOn.clm_bundle_apply (b := id) (ϕ := F) (v := s) hF hs

omit [VectorBundle ℝ A V] in
theorem along_add {s t : ∀ q, V q}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% t) p) (X : ∀ q, TangentSpace I q) :
    along D X (s + t) p = along D X s p + along D X t p :=
  DFunLike.congr_fun (D.isCovariantDerivativeOnUniv.add hs ht) (X p)

theorem along_sub {s t : ∀ q, V q}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% t) p) (X : ∀ q, TangentSpace I q) :
    along D X (s - t) p = along D X s p - along D X t p := by
  apply eq_sub_of_add_eq
  rw [← along_add D (mdifferentiableAt_sub_section hs ht) ht, sub_add_cancel]

omit [VectorBundle ℝ A V] in
theorem along_smul {s : ∀ q, V q} {f : M → ℝ}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, A)) (T% s) p)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (X : ∀ q, TangentSpace I q) :
    along D X (f • s) p = f p • along D X s p + mvfderiv I f p (X p) • s p :=
  DFunLike.congr_fun (D.isCovariantDerivativeOnUniv.leibniz hs hf) (X p)

theorem tensorial_diffHom
    (hF : MDifferentiableAt I (I.prod 𝓘(ℝ, A →L[ℝ] B))
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) p)
    (X : ∀ q, TangentSpace I q) :
    TensorialAt I A (fun s => diffHom D D' F X s p) p where
  smul {f s} hf hs := by
    have H : imageSection F (f • s) = f • imageSection F s := by
      funext y
      exact map_smul (F y) (f y) (s y)
    simp only [diffHom, Pi.sub_apply, H, along_smul D' (mdiff_imageSection F hF hs) hf,
      imageSection, along_smul D hs hf, map_add, map_smul, smul_sub]
    abel
  add {s t} hs ht := by
    have H : imageSection F (s + t) = imageSection F s + imageSection F t := by
      funext y
      exact map_add (F y) (s y) (t y)
    simp only [diffHom, Pi.sub_apply, H,
      along_add D' (mdiff_imageSection F hF hs) (mdiff_imageSection F hF ht),
      imageSection, along_add D hs ht, map_add]
    abel

variable [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
theorem smooth_along (hd : ContMDiffCovariantDerivativeOn A ∞ D.toFun U)
    {s : ∀ q, V q} {X : ∀ q, TangentSpace I q}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% (along D X s)) U :=
  ContMDiffOn.clm_bundle_apply (b := id) (ϕ := D s) (v := X)
    (hd.contMDiff (σ := s) (by simpa using hs)) hX

theorem smooth_diffHom (hd : ContMDiffCovariantDerivativeOn A ∞ D.toFun U)
    (hd' : ContMDiffCovariantDerivativeOn B ∞ D'.toFun U)
    (hF : ContMDiffOn I (I.prod 𝓘(ℝ, A →L[ℝ] B)) ∞
      (fun q => TotalSpace.mk' (A →L[ℝ] B) q (F q)) U)
    {s : ∀ q, V q} {X : ∀ q, TangentSpace I q}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, A)) ∞ (T% s) U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, B)) ∞ (T% (diffHom D D' F X s)) U :=
  (smooth_along D' hd' (smooth_imageSection F hF hs) hX).sub_section
    (smooth_imageSection F hF (smooth_along D hd hs hX))

end Curvature.Current
