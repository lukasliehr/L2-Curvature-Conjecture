import Curvature.Exterior.ModelData.Bounds
import Curvature.Exterior.ModelData.Data
import Curvature.Exterior.ModelData.Matching
import Curvature.Exterior.Comparison

/-!
# A common canonical model for the exterior comparison

Step 1 of `st:fd094-1:comparison`. The time and constant rule are
chosen before the input, the radius and the centre. The development
and its canonical jets use the same rescaled physical fields.
-/

open Metric Set
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.ModelData

open Einstein (X SpatialVector Sym)
open Einstein.FixedCylinder (Development)

theorem target_subset {τ a : ℝ} {C : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field}
    {V : Set X} {G : X → Sym 4} (d : Development τ a C h k V G) : target τ ⊆ V := by
  intro z hz
  have ht : z 0 ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr (hz.1.1.trans hz.1.2)).trans hz.1.1,hz.1.2⟩
  simpa only [Einstein.point_spacePart] using d.contains _ ht (Einstein.spacePart z) hz.2

theorem model {Λ A₃ : ℝ} (hΛ : 1 ≤ Λ) (h₃ : 0 ≤ A₃) :
    ∃ (τ : ℝ) (M : (ℕ → ℝ) → ℕ → ℝ), 0 < τ ∧
      (∀ A m, 0 < M A m) ∧
      (∀ A A' m, (∀ n ≤ max 3 (m+2), A n = A' n) → M A m = M A' m) ∧
      ∀ p : Parameters, p.Λ = Λ → p.A 3 = A₃ →
      ∀ (η : ℝ) (f : Fields), Input p η f →
      ∀ j, radius p.jIn ≤ radius j → ∀ c ∈ buffer (radius j) 0,
        f.amplitude j ∈ Icc (0:ℝ) 1 →
        let F := f.scaled (radius j) c
        ∃ (V : Set X) (G : X → Sym 4),
          Development τ (f.amplitude j) (M p.A) (F.spatial 0) (F.k 0) V G ∧
          Matching τ (f.amplitude j) (M p.A) (F.spatial 0) (F.k 0) G := by
  obtain ⟨τ,M,ht,hm,he,H⟩ := Einstein.FixedCylinder.model hΛ h₃
  refine ⟨τ,M,ht,hm,he,fun p hp hA η f d j hj c hc ha => ?_⟩
  have hd := data d hj hc
  rw [hp] at hd
  obtain ⟨V,G,hG⟩ := H p.A p.nonneg hA (f.amplitude j) ha _ _ hd
  exact ⟨V,G,hG,matching ht hd hG⟩

end Curvature.Exterior.ModelData
