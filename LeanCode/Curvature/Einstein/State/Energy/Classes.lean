import Curvature.Einstein.State.Metric
import Curvature.Wave.EnergyFamily

/-!
# State curves as H¹ and L² paths

For `st:fd029-1:normalized-energy`, use one H² lift for all
evaluations. Its derivative has a continuous spatial representative
given by the pointwise within-time derivative. This provides the L²
identity without any common exceptional set in time.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class indices)
open Reduction (E Op State)

variable {ι : Type*} {I : Set ℝ} {k : ℕ∞} {u : Field State} {t : ℝ}

/-- One term for each member of S, with the physical L² norm. -/
def familySize (S : Finset ι) (Z : ι → Field State) (t : ℝ) :=
  Real.sqrt (∑ i ∈ S, (eLpNorm (Z i t) 2 volume).toReal ^ 2)

theorem Curve.familySize_jets (h : Curve I k u) (m : ℕ) (ht : t ∈ I) :
    familySize (indices 3 m) (fun α => jets α u) t = size m (u t) := by
  rw [familySize,← h.size_sq_classical m ht,Real.sqrt_sq (by unfold size; positivity)]

theorem familySize_single (u : Field State) (t : ℝ) :
    familySize {()} (fun _ => u) t = (eLpNorm (u t) 2 volume).toReal := by
  rw [familySize,Finset.sum_singleton,Real.sqrt_sq ENNReal.toReal_nonneg]

theorem Curve.familySize_single (h : Curve I k u) (ht : t ∈ I) :
    familySize {()} (fun _ => u) t = size 0 (u t) := by
  rw [← h.familySize_jets 0 ht]
  have hi : indices 3 0 = {0} := by
    ext α
    simp [Sobolev.mem_indices,funext_iff]
  rw [hi]
  simp only [familySize,Finset.sum_singleton,jets,Mixed.derivs_zero]

namespace Energy

abbrev H₁ := Wave.H 3 40 1
abbrev L₂ := Wave.L 3 40

variable (h : Curve I ⊤ u)

def sectionH (t : ℝ) : H₁ :=
  Wave.lower (by norm_num : (1:ℝ) ≤ ↑(2:ℕ)) (h.atOrder 2 t)

def sectionD (t : ℝ) : L₂ :=
  Wave.physical 2 (derivWithin (h.atOrder 2) I t)

theorem sectionH_continuous : ContinuousOn (sectionH h) I :=
  (Wave.lower (by norm_num : (1:ℝ) ≤ ↑(2:ℕ))).continuous.comp_continuousOn
    (h.regular 2).continuousOn

theorem sectionD_continuous (hi : UniqueDiffOn ℝ I) : ContinuousOn (sectionD h) I :=
  (Wave.physical 2).continuous.comp_continuousOn
    ((h.regular 2).continuousOn_derivWithin hi (by simp))

theorem sectionH_value (t : ℝ) :
    Wave.value (sectionH h t) = Wave.physical 2 (h.atOrder 2 t) :=
  Wave.physical_lower _ _ _

theorem sectionH_ae (ht : t ∈ I) :
    (Wave.value (sectionH h t) : Domain → State) =ᵐ[volume] u t := by
  rw [sectionH_value]
  exact h.represents 2 ht

theorem sectionH_weak (j : Fin 3) (ht : t ∈ I) :
    (Wave.weakD j (sectionH h t) : Domain → State) =ᵐ[volume] spatial u j t := by
  have hw := (Wave.weakD_spec j (sectionH h t)).congr (ae_restrict_of_ae (sectionH_ae h ht))
    EventuallyEq.rfl
  have hc : ContDiffOn ℝ 1 (u t) (⊤ : TopologicalSpace.Opens Domain) :=
    ((h.smooth ht).of_le (by simp)).contDiffOn
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using!
    hw.unique (Sobolev.hasWeakDeriv_of_contDiffOn hc (axis j))

theorem sectionH_derivative (ht : t ∈ I) :
    HasDerivWithinAt (fun s => Wave.value (sectionH h s)) (sectionD h t) I t := by
  simp_rw [sectionH_value]
  exact (Wave.physical 2).hasFDerivAt.comp_hasDerivWithinAt t
    (((h.regular 2).differentiableOn (by simp)) t ht).hasDerivWithinAt

theorem sectionD_ae (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    (sectionD h t : Domain → State) =ᵐ[volume] fun x => derivWithin (fun s => u s x) I t := by
  let R := Hs.representativeMap (d := 3) (E := State) (s := (↑(2:ℕ) : ℝ)) (by norm_num)
  let V := derivWithin (h.atOrder 2) I t
  have hd := ((h.regular 2).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have hh (x : Domain) : HasDerivWithinAt (fun s => u s x) (R V x) I t := by
    let L := (BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ State) →L[ℝ] State).comp R
    exact (L.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_mem
      (fun r hr => (congrFun (h.representative 2 le_rfl hr) x).symm) ht
  exact ((Hs.realRepresentative_ae (by norm_num) V (Nat.cast_nonneg 2)).symm).trans
    (.of_forall fun x => ((hh x).derivWithin (hi _ ht)).symm)

end Energy
end Curvature.Einstein.Iteration
