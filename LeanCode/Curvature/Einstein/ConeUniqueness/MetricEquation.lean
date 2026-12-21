import Curvature.Einstein.ConeUniqueness.Polynomial

/-!
# The wave equation of the difference of two metrics

For `st:a3-end-wave:cones` (2), keep the first metric in the
principal operator. The correction uses the inverse difference
contracted against the second derivatives of the other metric.
It is a linear function of the value difference alone.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

namespace Difference

variable {D : Set X} {g h : X → Sym 4} {x : X}

def secondPart (D : Set X) (g : X → Sym 4) (a b : Fin 4) (x : X) :=
  dₐ D (fun y => jetWithin D g y b) a x

def matrixWave (D : Set X) (g h : X → Sym 4) (x : X) : Sym 4 :=
  ∑ a, ∑ b, (g x).val⁻¹ a b • (secondPart D g a b x - secondPart D h a b x)

theorem column_second (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hh : ContDiffOn ℝ ∞ h D) (hx : x ∈ D) (a b : Fin 4) :
    dₐ D (dₐ D (column g h) b) a x =
      coordinates (secondPart D g a b x - secondPart D h a b x) := by
  have he : EqOn (dₐ D (column g h) b) (fun y =>
      coordinates (jetWithin D g y b - jetWithin D h y b)) D :=
    fun y hy => column_derivative hu hg hh hy b
  rw [dₐ,fderivWithin_congr he (he hx)]
  exact column_derivative hu (jetWithin_smooth hu hg b) (jetWithin_smooth hu hh b) hx a

theorem column_wave (hu : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ ∞ g D)
    (hh : ContDiffOn ℝ ∞ h D) (hx : x ∈ D) :
    waveOp D g (column g h) x = coordinates (matrixWave D g h x) := by
  simp only [waveOp,matrixWave,map_sum,map_smul,column_second hu hg hh hx]

theorem matrixWave_entry (D : Set X) (g h : X → Sym 4) (x : X) (i j : Fin 4) :
    (matrixWave D g h x).val i j =
      (waveWithin D g x i j - waveWithin D h x i j) -
      ∑ a, ∑ b, (secondPart D h a b x).val i j * ((g x).val⁻¹ a b - (h x).val⁻¹ a b) := by
  let L := (entry 4 i j).comp (selfAdjoint.submodule ℝ (Mat 4)).subtypeL
  change L (matrixWave D g h x) = _
  simp only [matrixWave,map_sum,map_smul,map_sub,smul_eq_mul,waveWithin,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (g x).val⁻¹ a b * ((secondPart D g a b x).val i j - (secondPart D h a b x).val i j) =
    ((g x).val⁻¹ a b * (secondPart D g a b x).val i j -
      (h x).val⁻¹ a b * (secondPart D h a b x).val i j) - _
  ring

/-- Assemble the scalar rows into the ten orthonormal coordinates. -/
def assemble : (Upper 4 → Inputs 10 →L[ℝ] ℝ) →L[ℝ] Lower 10 :=
  LinearMap.toContinuousLinearMap {
    toFun A := (coordinates.toContinuousLinearMap.comp
      (independentEntries 4).symm.toContinuousLinearMap).comp (ContinuousLinearMap.pi A)
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro v
      change coordinates ((independentEntries 4).symm ((fun k => A k v) + (fun k => B k v))) = _
      rw [map_add,map_add]
      rfl
    map_smul' := by
      intro r A
      apply ContinuousLinearMap.ext
      intro v
      change coordinates ((independentEntries 4).symm (r • (fun k => A k v))) = _
      rw [map_smul,map_smul]
      rfl }

theorem assemble_apply {A : Upper 4 → Inputs 10 →L[ℝ] ℝ} {w : Inputs 10} {z : Sym 4}
    (h : ∀ k, A k w = z.val k.val.1 k.val.2) : assemble A w = coordinates z := by
  have he : (fun k => A k w) = independentEntries 4 z := funext h
  change coordinates ((independentEntries 4).symm fun k => A k w) = _
  rw [he,ContinuousLinearEquiv.symm_apply_apply]

theorem metric_linear (hu : UniqueDiffOn ℝ D)
    (hg : ContDiffOn ℝ ∞ g D) (hgd : MapsTo g D regular) (he : Equation D reducedSource g)
    (hh : ContDiffOn ℝ ∞ h D) (hhd : MapsTo h D regular) (he' : Equation D reducedSource h) :
    ∃ B : X → Lower 10, ContDiffOn ℝ ∞ B D ∧
      ∀ x ∈ D, waveOp D g (column g h) x = B x (inputs D (column g h) x) := by
  have rows (k : Upper 4) : ∃ A : X → Inputs 10 →L[ℝ] ℝ, ContDiffOn ℝ ∞ A D ∧
      ∀ x ∈ D, A x (inputs D (column g h) x) = (matrixWave D g h x).val k.val.1 k.val.2 := by
    let i := k.val.1
    let j := k.val.2
    obtain ⟨A,hA,hA'⟩ := polynomial_difference hu hg hgd hh hhd (source_degree i j)
    let C := fun x => ∑ a, ∑ b, (secondPart D h a b x).val i j • invDiff g h a b x
    have hc : ContDiffOn ℝ ∞ C D :=
      ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (symmetric_entry (dₐ_smooth hu (jetWithin_smooth hu hh b) a) i j).smul
          (invDiff_smooth hg hgd hh hhd a b)
    refine ⟨fun x => A x - C x,hA.sub hc,?_⟩
    intro x hx
    rw [sub_apply,hA' x hx,matrixWave_entry,he x hx,he' x hx]
    simp only [C,sum_apply,smul_apply,smul_eq_mul,invDiff_apply (hgd hx) (hhd hx)]
    rfl
  choose A hA hA' using rows
  have hc : ContDiffOn ℝ ∞ (fun x k => A k x) D := contDiffOn_pi.mpr hA
  refine ⟨_,assemble.contDiff.comp_contDiffOn hc,?_⟩
  intro x hx
  exact (column_wave hu hg hh hx).trans (assemble_apply (fun k => hA' k x hx)).symm

end Difference
end Curvature.Einstein.Cone
