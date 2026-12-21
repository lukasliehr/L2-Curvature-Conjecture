import Curvature.Bel.VacuumDivergence.Curvature
import Curvature.Bel.VacuumDivergence.Derivative

/-!
# Vacuum divergence of the Bel–Robinson tensor

Theorem 19.17 (`sc:bel:vacuum-divergence`). The vacuum hypothesis
is local. The divergence is the metric trace across the new derivative
slot and the first original slot, leaving three covariant arguments.
-/

open Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel
open Tensor Tensor.WeightedContractions VacuumDivergence

local notation "I" => 𝓘(ℝ,Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] {g : BilinearField I M} {p : M}
    (hg : IsLorentzian I g)

def divergence (A : Field Model M 0 4) : Field Model M 0 3 :=
  fun p => tracePair (hg.flat p) (covariantDerivative Bel.basis hg.toSmoothMetric A p)

theorem divergence_frame {e : Basis Slot ℝ (TangentSpace I p)}
    (he : Observer.LorentzFrame (hg.flat p).toLinearMap e 0)
    (A : Field Model M 0 4) (b c d : Slot) :
    components e 0 3 (divergence hg A p) (Fin.elim0,![b,c,d]) =
      ∑ a, WeylArray.sign a * entries e
        (Tensor.insert 0 (e a) (covariantDerivative Bel.basis hg.toSmoothMetric A p)) a b c d := by
  rw [divergence,tracePair_components _ _ (hg.symm p)]
  change (∑ i, ∑ j, (Matrix.of fun r s => hg.flat p (e r) (e s))⁻¹ i j *
    components e 0 5 _ (Fin.elim0, Fin.cons i (Fin.cons j ![b,c,d]))) = _
  rw [inverse_gram_eq he]
  have hv (a : Slot) : Fin.cons a ![b,c,d] = ![a,b,c,d] := by
    funext j; fin_cases j <;> rfl
  simp [entries,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,insert_basis,hv]

theorem vacuum_divergence (o : SpaceOrientation M) {U : Set M} (ho : IsOpen U)
    (hv : hg.VacuumOn U) (hp : p ∈ U) :
    divergence hg (QField hg o hg.curvatureTensor) p = 0 := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := lorentz_frame hg (by simp [Model,Slot]) p
  have hf : Observer.LorentzFrame (hg.flat p).toLinearMap e 0 := he
  have hW := vacuum_weyl hg ho hv
  have hR := (IsWeyl.entries (hW.weyl p hp) hf).toPairSkew
  have hB := bianchi hg ho hv hp hf
  apply (components e 0 3).injective
  funext ⟨A,B⟩
  rw [show A = Fin.elim0 from Subsingleton.elim _ _,
    show B = ![B 0,B 1,B 2] by funext i; fin_cases i <;> rfl,
    map_zero,Pi.zero_apply,divergence_frame hg hf]
  simp only [derivative_Q o hW hp,entries_add,bilinear_frame hf,Pi.add_apply]
  exact cancellation hB hR _ _ _

end Curvature.Bel
