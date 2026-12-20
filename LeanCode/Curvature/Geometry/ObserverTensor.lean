import Curvature.Geometry.Levels
import Curvature.Tensor.Bilinear

/-!
# Observer metric contractions in arbitrary variance

Part 2, `st:geometry:observer-def`. The Lorentzian lowering map is distinct
from the positive lowering map used in the norm. These definitions work
directly on the original tangent fibres.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.IsLorentzian

open Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {p : M} {T : TangentSpace I p} {r s : ℕ}

omit [IsManifold I 1 M] in
theorem observer_positive (hg : IsLorentzian I g) (ht : g p T T = -1)
    {u : TangentSpace I p} (hu : u ≠ 0) : 0 < form (g p).toBilinForm T u u := by
  obtain ⟨_, hb⟩ := hg.frame p
  exact hb.observer_pos (hg.symm p) ht hu

omit [IsManifold I 1 M] in
theorem observer_nondegenerate (hg : IsLorentzian I g) (ht : g p T T = -1) :
    (form (g p).toBilinForm T).Nondegenerate := by
  constructor
  · intro u hu
    exact by_contra fun h => (hg.observer_positive ht h).ne' (hu u)
  · intro u hu
    exact by_contra fun h => (hg.observer_positive ht h).ne' (hu u)

/-- Lowering with the positive observer form in the ambient fibre. -/
def observerFlat (hg : IsLorentzian I g) (ht : g p T T = -1) :
    TangentSpace I p ≃ₗ[ℝ] Dual ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  (form (g p).toBilinForm T).toDual (hg.observer_nondegenerate ht)

theorem observerFlat_apply (hg : IsLorentzian I g) (ht : g p T T = -1) (u v : TangentSpace I p) :
    hg.observerFlat ht u v = g p u v + 2 * g p u T * g p v T :=
  form_apply _ _ _ _

theorem observerFlat_symm (hg : IsLorentzian I g) (ht : g p T T = -1) (u v : TangentSpace I p) :
    hg.observerFlat ht u v = hg.observerFlat ht v u :=
  form_symm (g := (g p).toBilinForm) (hg.symm p) _ _ _

/-- Squared length of a mixed tensor. -/
def observerSquared (hg : IsLorentzian I g) (ht : g p T T = -1)
    (F : Tensor (TangentSpace I p) r s) : ℝ := Tensor.metricPair (hg.observerFlat ht) r s F F

def observerNorm (hg : IsLorentzian I g) (ht : g p T T = -1)
    (F : Tensor (TangentSpace I p) r s) : ℝ := Tensor.metricNorm (hg.observerFlat ht) F

theorem observerSquared_positive (hg : IsLorentzian I g) (ht : g p T T = -1)
    {F : Tensor (TangentSpace I p) r s} (hF : F ≠ 0) : 0 < hg.observerSquared ht F := by
  obtain ⟨_, hb⟩ := hg.frame p
  obtain ⟨c, hc, h⟩ := hb.adapt (hg.symm p) ht
  have he (i j) : hg.observerFlat ht (c i) (c j) = if i = j then 1 else 0 := by
    have H := h.ortho i j
    rw [hc] at H
    exact H
  exact Tensor.metricPair_positive he hF

theorem observerSquared_nonneg (hg : IsLorentzian I g) (ht : g p T T = -1)
    (F : Tensor (TangentSpace I p) r s) : 0 ≤ hg.observerSquared ht F := by
  by_cases h : F = 0
  · simp [h, observerSquared]
  exact (hg.observerSquared_positive ht h).le

theorem observerNorm_sq (hg : IsLorentzian I g) (ht : g p T T = -1)
    (F : Tensor (TangentSpace I p) r s) : hg.observerNorm ht F ^ 2 = hg.observerSquared ht F :=
  Real.sq_sqrt (hg.observerSquared_nonneg ht F)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every adapted Lorentz frame computes the same sum of squares. -/
theorem observerSquared_ortho (hg : IsLorentzian I g) (ht : g p T T = -1)
    {b : Basis ι ℝ (TangentSpace I p)} {k : ι}
    (hb : LorentzFrame (g p).toBilinForm b k) (hT : b k = T)
    (F : Tensor (TangentSpace I p) r s) :
    hg.observerSquared ht F = ∑ i, (Tensor.components b r s F i) ^ 2 := by
  have he (i j) : hg.observerFlat ht (b i) (b j) = if i = j then 1 else 0 := by
    have H := hb.ortho i j
    rw [hT] at H
    exact H
  simp only [observerSquared, Tensor.metricPair_ortho he, sq]

/-- Full contraction in an arbitrary basis, with the original upper and lower
orders and the inverse form only in the covector slots. -/
theorem observerSquared_components (hg : IsLorentzian I g) (ht : g p T T = -1)
    (b : Basis ι ℝ (TangentSpace I p)) (F : Tensor (TangentSpace I p) r s) :
    let Q := Matrix.of fun i j => hg.observerFlat ht (b i) (b j)
    hg.observerSquared ht F =
      ∑ i : Tensor.Index ι r s, ∑ j : Tensor.Index ι r s,
        Tensor.components b r s F i * Tensor.components b r s F j *
          ((∏ k, Q (i.1 k) (j.1 k)) * ∏ k, Q⁻¹ (i.2 k) (j.2 k)) :=
  Tensor.metricPair_components b _ (hg.observerFlat_symm ht) F F

/-- On a wholly covariant tensor the geometric tensor-product norm reduces to
the multilinear contraction already used for the curvature jets. -/
theorem observerSquared_covariant (hg : IsLorentzian I g) (ht : g p T T = -1)
    (b : Basis ι ℝ (TangentSpace I p)) (F : Tensor (TangentSpace I p) 0 s) :
    letI := tangent_finite I p
    hg.observerSquared ht F =
      contract (form (g p).toBilinForm T) b
        (Tensor.covariantEquiv _ s F) (Tensor.covariantEquiv _ s F) := by
  letI := tangent_finite I p
  obtain ⟨_, hb⟩ := hg.frame p
  obtain ⟨c, hc, h⟩ := hb.adapt (hg.symm p) ht
  have ho : OrthoFrame (form (g p).toBilinForm T) c := by rw [← hc]; exact h.ortho
  rw [hg.observerSquared_ortho ht h hc, ho.contract_eq_sq]
  simp only [Tensor.Index, Fintype.sum_prod_type, Fintype.sum_unique,
    Tensor.components_eq_evaluate, ← Tensor.covariant_apply]
  rfl

end Curvature.IsLorentzian
