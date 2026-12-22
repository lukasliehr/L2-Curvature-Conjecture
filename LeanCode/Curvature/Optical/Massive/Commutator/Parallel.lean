import Curvature.Optical.Massive.Commutator.Geometry
import Curvature.Optical.Planar.Parallel

/-!
# Parallel components of arbitrary mixed tensor fields

Use the dual derivative of the transported metric itself. This
avoids any uniform comparison requirement on the optical plane.
The transition laws differentiate both kinds of slot, including
the additional covector slot in the commutator.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Commutator

open Sharp (X)
open Sharp.Frame (basis Word SlabField Smooth words)
open Sharp.Frame.Spatial (array)
open Tensor (transition frameMatrix)
open Planar (Variation)
open CutTrace (Base)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) {z : Base} {p q : ℕ}

local notation "U" => ClosedData.cylinder 0 s X

theorem basis_transition (ht : t ∈ Icc 0 s) (x : X) :
    Variation (Icc 0 s) t (fun r => transition (H.e r x) basis)
      (-(frameMatrix basis (H.A (t,x)) * transition (H.e t x) basis)) := by
  intro i j
  have hd := (basis.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _
    (H.parallel.derivative t ht x j)
  refine hd.congr_deriv ?_
  change basis.dualBasis i (-H.A (t,x) (H.e t x j)) = _
  rw [map_neg,Matrix.neg_apply,Matrix.mul_apply]
  simp only [Tensor.frameMatrix_apply,Tensor.transition_apply]
  exact congrArg Neg.neg (Tensor.evaluation_sum basis
    ((basis.dualBasis i).comp (H.A (t,x)).toLinearMap) (H.e t x j)).symm

theorem dual_apply (hz : z ∈ U) (i : Fin 2) (u : X) :
    (H.e z.1 z.2).dualBasis i u = H.γ z u (H.e z.1 z.2 i) := by
  rw [Basis.dualBasis_apply]
  exact ((H.ortho hz).coord u i).symm

theorem dual_transition (ht : t ∈ Icc 0 s) (x : X) :
    Variation (Icc 0 s) t (fun r => transition basis (H.e r x))
      (transition basis (H.e t x) * frameMatrix basis (H.A (t,x))) := by
  intro i j
  have hz : (t,x) ∈ U := ClosedData.mem ht
  have hd := H.dual_derivative hz i (basis j)
  refine (hd.congr_of_mem ?_ ht).congr_deriv ?_
  · intro r hr
    exact dual_apply H (z := (r,x)) (ClosedData.mem hr) i (basis j)
  rw [← dual_apply H hz, Matrix.mul_apply]
  simp only [Tensor.frameMatrix_apply,Tensor.transition_apply]
  exact (Tensor.evaluation_sum basis ((H.e t x).dualBasis i) (H.A (t,x) (basis j))).symm

theorem entry_time {F : SlabField p q} (hf : Smooth s F)
    (ht : t ∈ Icc 0 s) (x : X) (I : Word p) (L : Word q) :
    HasDerivWithinAt (fun r => Tensor.components (H.e r x) p q (F (r,x)) (I,L))
      (Tensor.components (H.e t x) p q (H.Dt F (t,x)) (I,L)) (Icc 0 s) t := by
  let d := Matrix.of fun i j =>
    derivWithin (fun r => Tensor.components basis p q (F (r,x)) (i,j)) (Icc 0 s) t
  have hd : Variation (Icc 0 s) t (fun r => array basis (F (r,x))) d :=
    fun i j => Planar.Geometry.time_derivative (hf i j) ht x
  have h := Variation.parallel (dual_transition H ht x) (basis_transition H ht x) hd I L
  have he (r : ℝ) (B : Tensor X p q) :
      Tensor.components (H.e r x) p q B (I,L) =
        Tensor.act (transition basis (H.e r x)) (transition (H.e r x) basis)
          (array basis B) I L := by
    rw [Tensor.act_apply,Tensor.components_transition basis]
    rfl
  have hc : array basis (H.Dt F (t,x)) =
      Tensor.covar (frameMatrix basis (H.A (t,x))) (array basis (F (t,x))) d := by
    ext i j
    rw [array, Matrix.of_apply, Hodge.Geometry.Dt, Transported.Dt, SectionCurl.Dt,
      LinearEquiv.apply_symm_apply]
  rw [he t (H.Dt F (t,x)),hc]
  exact h.congr (fun _ _ => he _ _) (he _ _)

theorem list_time {F : SlabField p q} (hf : Smooth s F)
    (ht : t ∈ Icc 0 s) (x : X) :
    HasDerivWithinAt (fun r => H.list F (r,x)) (H.list (H.Dt F) (t,x)) (Icc 0 s) t := by
  have hd : HasDerivWithinAt (fun r => (H.list F (r,x)).ofLp)
      (H.list (H.Dt F) (t,x)).ofLp (Icc 0 s) t :=
    hasDerivWithinAt_pi.mpr fun w => entry_time H hf ht x ((words p q).symm w).1
      ((words p q).symm w).2
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word (p+q) => ℝ)).symm
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd

theorem smooth_entry {F : SlabField p q} (hf : Smooth s F) (I : Word p) (L : Word q) :
    ContDiffOn ℝ ∞ (fun z : Base => Tensor.components (H.e z.1 z.2) p q (F z) (I,L)) U := by
  have he (i j) : ContDiffOn ℝ ∞ (fun z : Base => transition (H.e z.1 z.2) basis i j) U :=
    (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn (H.parallel.smooth j)
  have hc (i j) : ContDiffOn ℝ ∞ (fun z : Base => transition basis (H.e z.1 z.2) i j) U :=
    (CutTrace.coefficient_smooth H j i).congr fun z hz => dual_apply H hz i _
  simp_rw [fun z : Base => Tensor.components_transition basis (H.e z.1 z.2) (F z) I L]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact ((contDiffOn_prod fun _ _ => hc _ _).mul
    (contDiffOn_prod fun _ _ => he _ _)).mul (hf _ _)

theorem list_smooth {F : SlabField p q} (hf : Smooth s F) :
    ContDiffOn ℝ ∞ (H.list F) U :=
  (contDiffOn_piLp 2).mpr fun w =>
    smooth_entry H hf ((words p q).symm w).1 ((words p q).symm w).2

theorem list_derivative {F : SlabField p q} (hf : Smooth s F) (hz : z ∈ U) :
    SectionCurl.Commutator.D (Time.Domain.closedInterval H.d.lt) SectionCurl.Commutator.T
      (H.list F) z = H.list (H.Dt F) z := by
  let J := Time.Domain.closedInterval H.d.lt
  have he := SectionCurl.Commutator.D_time (J := J) (list_smooth H hf) hz
  have hu := J.uniqueDiff _ hz.1
  exact (he.derivWithin hu).symm.trans ((list_time H hf hz.1 z.2).derivWithin hu)

end Curvature.Optical.Massive.Commutator
