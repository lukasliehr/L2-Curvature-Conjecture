import Curvature.Optical.CutTrace.Coefficients

/-!
# Transport of the corrected rotation entries

For `st:a16-null-curvature:trace`, take the torsion components
in the same transported frame throughout. The time derivative of ζ
cancels from the derivative of the corrected rotation form. All time
derivatives below are within the given interval, including at the caps.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (basis SlabField Word Smooth)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t : ℝ} (H : Hodge.Setting s E M) {z : Base}

local notation "W" => ClosedData.cylinder 0 s X

def correction (i : Pair) (z : Base) :=
  coefficient H i 0 z * first H H.zeta 1 z - coefficient H i 1 z * first H H.zeta 0 z

def remainder (i : Pair) (z : Base) := rotation H i z - correction H i z

def source (i : Pair) (z : Base) :=
  ∑ j, (second H H.χ i j z * first H H.zeta j z +
    second H H.χ j j z * first H H.kappaBar i z)

def drift (i : Pair) (z : Base) :=
  second H H.χ i 0 z * first H H.zeta 1 z - second H H.χ i 1 z * first H H.zeta 0 z

def rate (i : Pair) (z : Base) :=
  H.n z * (coefficient H i 0 z * (source H 1 z - drift H 0 z) -
    coefficient H i 1 z * (source H 0 z + drift H 1 z))

theorem rotation_smooth (i : Pair) : ContDiffOn ℝ ∞ (rotation H i) W := by
  let J := Time.Domain.closedInterval H.d.lt
  have h₀ := H.parallel.smooth 0
  have hΓ := H.P.commutator_metric.Γ_smooth
  have hr := SectionCurl.Commutator.smooth_spatial («J» := J) h₀
  exact (H.γ_smooth.clm_apply ((hr.clm_apply (contDiffOn_const (c := basis i))).add
    ((hΓ.clm_apply (contDiffOn_const (c := basis i))).clm_apply h₀))).clm_apply
      (H.parallel.smooth 1)

theorem chi_smooth : Smooth s H.χ :=
  fun i j _ h => (H.P.smooth_χ (H.on_face h) i j).regular h

theorem dual_time (hz : z ∈ W) (i j : Pair) :
    HasDerivWithinAt (fun r => coefficient H i j (r,z.2))
      (H.n z * ∑ k, coefficient H i k z * second H H.χ k j z) (Icc 0 s) z.1 := by
  refine (H.dual_derivative hz j (basis i)).congr_deriv ?_
  rw [H.P.A_apply (H.on_face hz),H.P.K_apply]
  apply congrArg (H.n z * ·)
  conv_lhs => rw [← coefficient_axis H hz i]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,second,Hodge.Geometry.χ,H.P.χ_apply]

theorem torsion_source (hz : z ∈ W) (j : Pair) :
    first H H.torsionQ j z = first H (H.Dt H.zeta) j z + H.n z * source H j z := by
  rw [first,H.torsionQ_apply,H.dot_eq hz (H.ortho hz),H.tr_eq hz (H.ortho hz)]
  simp only [H.P.K_apply,first,second,source,Fin.sum_univ_two,Hodge.Geometry.K,
    Hodge.Geometry.χ,H.P.χ_apply]
  ring

namespace Assumptions

variable {H} {P : Planar.Geometry K s} (h : Assumptions H P η)
include h

theorem first_eq {F : SlabField 0 1} (hz : z ∈ W) (i : Pair) :
    Tensor.components (P.e z.1 z.2) 0 1 (F z) (Fin.elim0,fun _ => i) = first H F i z := by
  rw [h.frame z hz,Tensor.oneForm_component]
  rfl

theorem second_eq {F : SlabField 0 2} (hz : z ∈ W) (i j : Pair) :
    Tensor.components (P.e z.1 z.2) 0 2 (F z) (Fin.elim0,![i,j]) = second H F i j z := by
  rw [h.frame z hz,Tensor.components_eq_evaluate,
    Subsingleton.elim ((H.e z.1 z.2).dualBasis ∘ Fin.elim0) Fin.elim0]
  exact value_two _ _

theorem first_smooth {F : SlabField 0 1} (hf : Smooth s F) (i : Pair) :
    ContDiffOn ℝ ∞ (first H F i) W :=
  (P.smooth_entry hf Fin.elim0 (fun _ => i)).congr fun _ hz => (h.first_eq hz i).symm

theorem second_smooth {F : SlabField 0 2} (hf : Smooth s F) (i j : Pair) :
    ContDiffOn ℝ ∞ (second H F i j) W :=
  (P.smooth_entry hf Fin.elim0 ![i,j]).congr fun _ hz => (h.second_eq hz i j).symm

theorem time_eq {r q : ℕ} (F : SlabField r q) (hz : z ∈ W) :
    P.Dt F z = H.Dt F z := by
  rw [Planar.Geometry.Dt,Hodge.Geometry.Dt,Transported.Dt,SectionCurl.Dt,
    SectionCurl.Dt,h.connection z hz]

theorem first_time {F : SlabField 0 1} (hf : Smooth s F) (hz : z ∈ W) (i : Pair) :
    HasDerivWithinAt (fun t => first H F i (t,z.2)) (first H (H.Dt F) i z) (Icc 0 s) z.1 := by
  have he := P.entry_time hf hz.1 z.2 Fin.elim0 (fun _ => i)
  refine HasDerivWithinAt.congr_deriv (he.congr_of_mem ?_ hz.1) ?_
  · intro r hr
    exact (h.first_eq (F := F) (z := (r,z.2)) (ClosedData.mem hr) i).symm
  exact (h.first_eq (F := P.Dt F) hz i).trans
    (congrArg (fun T => oneFormEquiv X T (H.e z.1 z.2 i)) (h.time_eq F hz))

theorem transport (ht : t ∈ Icc 0 s) (x : X) (i : Pair) :
    HasDerivWithinAt (fun r => remainder H i (r,x)) (rate H i (t,x)) (Icc 0 s) t := by
  have hz : (t,x) ∈ W := ClosedData.mem ht
  have hr := H.rotation_derivative H.parallel.smooth H.parallel.ortho H.parallel.derivative
    ht x (basis i)
  have hc (j) := dual_time H hz i j
  have hu (j) := h.first_time H.zeta_smooth hz j
  refine (hr.sub (((hc 0).mul (hu 1)).sub ((hc 1).mul (hu 0)))).congr_deriv ?_
  change coefficient H i 0 (t,x) * first H H.torsionQ 1 (t,x) -
    coefficient H i 1 (t,x) * first H H.torsionQ 0 (t,x) - _ = _
  rw [torsion_source H hz,torsion_source H hz]
  simp only [Fin.sum_univ_two,rate,drift]
  ring

theorem correction_smooth (i : Pair) : ContDiffOn ℝ ∞ (correction H i) W :=
  ((coefficient_smooth H i 0).mul (h.first_smooth H.zeta_smooth 1)).sub
    ((coefficient_smooth H i 1).mul (h.first_smooth H.zeta_smooth 0))

theorem remainder_smooth (i : Pair) : ContDiffOn ℝ ∞ (remainder H i) W :=
  (rotation_smooth H i).sub (h.correction_smooth i)

theorem rate_smooth (i : Pair) : ContDiffOn ℝ ∞ (rate H i) W := by
  have hc := h.second_smooth (chi_smooth H)
  have hu := h.first_smooth H.zeta_smooth
  have hq := h.first_smooth H.kappaBar_smooth
  have ha (j) : ContDiffOn ℝ ∞ (source H j) W :=
    ContDiffOn.sum fun k _ => ((hc j k).mul (hu k)).add ((hc k k).mul (hq j))
  have hb (j) : ContDiffOn ℝ ∞ (drift H j) W :=
    ((hc j 0).mul (hu 1)).sub ((hc j 1).mul (hu 0))
  exact H.n_smooth.mul (((coefficient_smooth H i 0).mul ((ha 1).sub (hb 0))).sub
    ((coefficient_smooth H i 1).mul ((ha 0).add (hb 1))))

end Assumptions
end Curvature.Optical.CutTrace
