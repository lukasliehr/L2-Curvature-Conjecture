import Curvature.Sharp.Frame.Time.Components

/-!
# Relabelling slots of the same variance

The operation on tensors reindexes each tensor power. In the
parallel frame this gives a fixed permutation of coefficients.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}

namespace SlabField

def perm (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    Tensor X p q ≃ₗ[ℝ] Tensor X p q :=
  TensorProduct.congr (PiTensorProduct.reindex ℝ (fun _ : Fin p => X) σ)
    (PiTensorProduct.reindex ℝ (fun _ : Fin q => Dual ℝ X) τ)

theorem perm_components (e : Basis₂) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    (U : Tensor X p q) (I : Word p) (J : Word q) :
    Tensor.components e p q (perm σ τ U) (I,J) =
      Tensor.components e p q U (I ∘ σ,J ∘ τ) := by
  induction U using Tensor.induction e with
  | zero => simp
  | add u v hu hv => simp only [map_add,Pi.add_apply,hu,hv]
  | smul a u hu => simp only [map_smul,Pi.smul_apply,hu]
  | elem v w =>
    have he : perm σ τ (Tensor.elementary v w) =
        Tensor.elementary (v ∘ σ.symm) (w ∘ τ.symm) := by
      simp only [perm,Tensor.elementary,TensorProduct.congr_tmul,PiTensorProduct.reindex_tprod]
      rfl
    rw [he,Tensor.components_elementary,Tensor.components_elementary]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Equiv.prod_comp σ (fun i => e.dualBasis (I i) ((v ∘ σ.symm) i))]
      simp
    · rw [← Equiv.prod_comp τ (fun i => (w ∘ τ.symm) i (e (J i)))]
      simp

end SlabField

open SlabField

theorem Smooth.perm {U : SlabField p q} (hu : Smooth T U)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    Smooth T (SlabField.perm σ τ ∘ U) := by
  intro I J
  simp only [Function.comp_apply,perm_components]
  exact hu _ _

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A)

theorem commute {U : SlabField p q} (hu : Smooth T U)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) (ht : t ∈ Icc 0 T) (x : X) :
    D.D (perm σ τ ∘ U) (t,x) = perm σ τ (D.D U (t,x)) := by
  apply (Tensor.components (A.e t x) p q).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  have h := D.component (hu.perm σ τ) ht x I J
  simp only [Function.comp_apply,perm_components] at h
  rw [perm_components]
  exact (h.derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)).symm.trans
    ((D.component hu ht x (I ∘ σ) (J ∘ τ)).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht))

end TimeConnection
end Curvature.Sharp.Frame
