import Curvature.Geometry.NormScaling
import Curvature.Geometry.ObserverComparison

/-!
# Rescaling unit observers, their positive forms and covariant norms

`st:fd008-1:observer`. The time orientation is tested by a timelike
reference vector. The statement is valid in arbitrary finite dimension,
including the four-dimensional Lorentzian case.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Observer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} {W T : V} {r a : ℝ} {p : ℕ}

theorem scaled_pair (g : LinearMap.BilinForm ℝ V) (hr : 0 < r) (u v : V) :
    ((r ^ 2)⁻¹ • g) (r • u) (r • v) = g u v := by
  simp only [LinearMap.smul_apply, smul_eq_mul, map_smul]
  field_simp

theorem scaled_unit (hr : 0 < r) (hw : g W W = -1) :
    ((r ^ 2)⁻¹ • g) (r • W) (r • W) = -1 :=
  (scaled_pair g hr _ _).trans hw

/-- Keeping the same timelike reference vector specifies the same positive cone. -/
theorem scaled_future (hr : 0 < r) (hw : g W W = -1) (ht : g T T < 0) (h : g W T < 0) :
    let G := (r ^ 2)⁻¹ • g
    G (r • W) (r • W) = -1 ∧ G T T < 0 ∧ G (r • W) T = r⁻¹ * g W T ∧ G (r • W) T < 0 := by
  have he : ((r ^ 2)⁻¹ • g) (r • W) T = r⁻¹ * g W T := by
    simp only [LinearMap.smul_apply, smul_eq_mul, map_smul]
    field_simp
  exact ⟨scaled_unit hr hw, mul_neg_of_pos_of_neg (by positivity : 0 < (r ^ 2)⁻¹) ht,
    he, he.trans_lt (mul_neg_of_pos_of_neg (inv_pos.mpr hr) h)⟩

theorem scaled_form (g : LinearMap.BilinForm ℝ V) (hr : 0 < r) (W : V) :
    form ((r ^ 2)⁻¹ • g) (r • W) = (r ^ 2)⁻¹ • form g W := by
  ext u v
  simp only [form_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
  field_simp

variable {ι : Type*} [DecidableEq ι] {b : Basis ι ℝ V} {t : ι}

theorem LorentzFrame.rescale (hb : LorentzFrame g b t) (hr : 0 < r) :
    LorentzFrame ((r ^ 2)⁻¹ • g) (b.map (LinearEquiv.smulOfNeZero ℝ V r hr.ne')) t := by
  intro i j
  rw [Basis.map_apply, Basis.map_apply]
  exact (scaled_pair g hr (b i) (b j)).trans (hb i j)

variable [Fintype ι]

theorem LorentzFrame.scaled_positive (hb : LorentzFrame g b t) (hs : ∀ u v, g u v = g v u)
    (hr : 0 < r) (hw : g W W = -1) (v : V) (hv : v ≠ 0) :
    0 < form ((r ^ 2)⁻¹ • g) (r • W) v v := by
  rw [scaled_form g hr]
  exact Tensor.positive_rescale (fun _ h => hb.observer_pos hs hw h) hr v hv

theorem LorentzFrame.norm_rescale [FiniteDimensional ℝ V] (hb : LorentzFrame g b t)
    (hs : ∀ u v, g u v = g v u) (hr : 0 < r) (hw : g W W = -1)
    (ha : 0 ≤ a) (F : Tensor V 0 p) :
    let Q := form g W
    let Q' := form ((r ^ 2)⁻¹ • g) (r • W)
    let L := Q.toDual (Tensor.positive_nondegenerate (fun _ h => hb.observer_pos hs hw h))
    let L' := Q'.toDual (Tensor.positive_nondegenerate (hb.scaled_positive hs hr hw))
    Tensor.metricNorm L' (a • F) = a * r ^ p * Tensor.metricNorm L F := by
  apply Tensor.metricNorm_scale hr ha
  intro u v
  exact DFunLike.congr_fun (DFunLike.congr_fun (scaled_form g hr W) u) v

end Curvature.Observer

namespace Curvature.IsLorentzian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g G : BilinearField I M}
    {x : M} {W : TangentSpace I x} {r a : ℝ} {p : ℕ}

omit [IsManifold I 1 M] [FiniteDimensional ℝ E] in
theorem scaled_unit_on_fibre (hr : 0 < r) (hw : g x W W = -1)
    (he : ∀ u v, G x u v = (r ^ 2)⁻¹ * g x u v) :
    G x (r • W) (r • W) = -1 :=
  (he _ _).trans (Observer.scaled_unit (g := (g x).toBilinForm) hr hw)

/-- The observer norm on the actual tangent fibre obeys the same law. -/
theorem observerNorm_rescale (hg : IsLorentzian I g) (hG : IsLorentzian I G)
    (hr : 0 < r) (hw : g x W W = -1)
    (he : ∀ u v, G x u v = (r ^ 2)⁻¹ * g x u v)
    (ha : 0 ≤ a) (F : Tensor (TangentSpace I x) 0 p) :
    hG.observerNorm (scaled_unit_on_fibre hr hw he) (a • F) = a * r ^ p * hg.observerNorm hw F := by
  letI := tangent_finite I x
  apply Tensor.metricNorm_scale hr ha
  intro u v
  rw [hG.observerFlat_apply, hg.observerFlat_apply, he, he, he, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end Curvature.IsLorentzian
