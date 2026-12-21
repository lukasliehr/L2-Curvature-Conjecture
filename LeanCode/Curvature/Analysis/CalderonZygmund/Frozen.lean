import Curvature.Analysis.CalderonZygmund.Frozen.Divergence
import Curvature.Weighted.EllipticNorms.Arrays

/-!
# The frozen Hessian on the two required spaces

Part 3, Lemma 11.28 (`st:cz-b:frozen`). For a coefficient in the
specified spectral interval, `Data.operator` is the frozen Hessian
on Lᵖ. Its L² realization is `Data.two`. The pointwise formula on
classes, the bound, compatibility and symbol are proved respectively
in `formula`, `norm_operator`, `agreement` and `fourier`. The identity
below only needs square-integrable first and second weak derivatives.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

def weakHessian (O : Weighted.Region) (u : X → ℂ) : X → Hessian :=
  pack (fun i j x => Weighted.hessian O u x i j)

theorem weakHessian_length (O : Weighted.Region) (u : X → ℂ) (x : X) :
    ‖weakHessian O u x‖ = ‖Weighted.hessian O u x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weakHessian,pack_sq,Curvature.Elliptic.hessian_sq]

theorem weakHessian_symm (O : Weighted.Region) (u : X → ℂ) (x : X) (i j : Fin 3) :
    weakHessian O u x (i,j) = weakHessian O u x (j,i) := by
  change Weighted.derivative O (Mixed.unitIndex i + Mixed.unitIndex j) u x =
    Weighted.derivative O (Mixed.unitIndex j + Mixed.unitIndex i) u x
  rw [add_comm]

variable {u : X → ℂ}

theorem mem_partial (hu : MemWkp ⊤ 2 2 u) {α : Weighted.Index} (hα : Weighted.degree α ≤ 2) :
    MemLp (Weighted.derivative ⊤ α u) 2 volume := by
  obtain ⟨g,hg,hm⟩ := hu α hα
  have he := hm.ae_eq (Weighted.derivative_unique hg).symm
  simpa only [Weighted.vol_top] using he

theorem mem_hessian (hu : MemWkp ⊤ 2 2 u) : MemLp (weakHessian ⊤ u) 2 volume :=
  memLp_piLp_iff.mpr fun k => mem_partial hu
    (α := Mixed.unitIndex k.1 + Mixed.unitIndex k.2) (by simp)

theorem weak_local (hu : MemWkp ⊤ 2 2 u) : Weighted.LocalSobolev ⊤ 2 u := by
  have h₀ : MemLp u 2 volume := by
    simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hu.memLp
  refine ⟨fun _ _ _ => h₀.restrict _,fun α => ?_⟩
  obtain ⟨w,hw,hm⟩ := hu α.val (Weighted.mem_indices.mp α.property)
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hm
  exact ⟨w,fun _ _ _ => hm.restrict _,hw⟩

namespace Data
variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

theorem recover (hu : MemWkp ⊤ 2 2 u) :
    weakHessian ⊤ u =ᵐ[volume] h.action (fun x => trace A (weakHessian ⊤ u x)) := by
  let v (i : Fin 3) (x : X) := Weighted.gradient ⊤ u x i
  have hv (i : Fin 3) : MemLp (v i) 2 volume :=
    mem_partial hu (α := Mixed.unitIndex i) (by simp)
  have he := weak_local hu
  have hh : Rows v (weakHessian ⊤ u) :=
    (Curvature.Elliptic.weak_hessian_iff (he.of_le (by decide : 1 ≤ 2)).weak_gradient).mp
      he.weak_hessian
  exact h.symmetric_rows hv (mem_hessian hu) hh (weakHessian_symm _ _)

theorem frozen_hessian (hu : MemWcompact 2 2 u) :
    let F := fun x => trace A (weakHessian ⊤ u x)
    MemLp F 2 volume ∧ MemLp (weakHessian ⊤ u) 2 volume ∧
      weakHessian ⊤ u =ᵐ[volume] h.two (asTwo F) :=
  ⟨trace_mem _ (mem_hessian hu.1),mem_hessian hu.1,
    (h.recover hu.1).trans (h.two_ae _).symm⟩

theorem frozen {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) :
    let hp' : 1 < p := one_lt_two.trans_le hp
    ‖h.operator hp'‖ ≤ Localization.constant p lam Λ ∧
    (∀ (f : LP p) (g : L2), ⇑f =ᵐ[volume] g → ⇑(h.operator hp' f) =ᵐ[volume] h.two g) ∧
    (∀ i j (f : L2), (𝓕 (h.components T i j f) : L2) =ᵐ[volume]
      fun ξ => (symbol A i j ξ : ℂ) * (𝓕 f : L2) ξ) ∧
    (∀ u : X → ℂ, MemWcompact 2 2 u →
      weakHessian ⊤ u =ᵐ[volume] h.action (fun x => trace A (weakHessian ⊤ u x))) :=
  ⟨h.norm_operator _,fun _ _ => h.agreement _,h.fourier,fun _ hu => h.recover hu.1⟩

end Data
end Curvature.Elliptic.CZ.Frozen
