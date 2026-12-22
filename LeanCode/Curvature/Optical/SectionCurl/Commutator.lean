import Curvature.Optical.SectionCurl.Commutator.Spatial
import Curvature.Optical.SectionCurl.Commutator.Vector

/-!
# Commutator of the time and spatial section connections

Lemma 72.4 (`st:alignment:commutator`). The time form is half
the metric derivative. The first free index of the gradient is
the derivative index. The vector version in `Metric.vector`
lowers the result with the same metric. All derivatives use the
actual time domain, including every attained endpoint.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Sharp.Frame (basis SlabField)
open Chart (Form)
open Tensor (oneFormEquiv)

variable {J : Time.Domain} {γ : Base → Form X} {z : Base}

theorem Dt_congr {F G : SlabField 0 2} (he : EqOn F G (strip J)) (hz : z ∈ strip J) :
    Dt J.carrier (A J γ) F z = Dt J.carrier (A J γ) G z := by
  have hh (i j) : EqOn (fun t => Tensor.components basis 0 2 (F (t,z.2)) (i,j))
      (fun t => Tensor.components basis 0 2 (G (t,z.2)) (i,j)) J.carrier := by
    intro t ht
    dsimp only
    rw [he (show (t,z.2) ∈ strip J from ⟨ht,mem_univ _⟩)]
  unfold Dt
  rw [he hz]
  simp only [fun i j => derivWithin_congr (hh i j) (hh i j hz.1)]

def read (ξ : SlabField 0 1) (z : Base) : One :=
  (oneFormEquiv X (ξ z)).toContinuousLinearMap

theorem covector_read (ξ : SlabField 0 1) : covector (read ξ) = ξ := by
  funext z
  exact (oneFormEquiv X).symm_apply_apply _

theorem read_smooth {ξ : SlabField 0 1}
    (hξ : ∀ i j, ContDiffOn ℝ ∞ (fun z => Tensor.components basis 0 1 (ξ z) (i,j)) (strip J)) :
    ContDiffOn ℝ ∞ (read ξ) (strip J) := by
  have hc (i) : ContDiffOn ℝ ∞ (fun z => oneFormEquiv X (ξ z) (basis i)) (strip J) := by
    simpa only [Tensor.oneForm_component,Matrix.cons_val_zero] using hξ Fin.elim0 ![i]
  have h : ContDiffOn ℝ ∞ (fun z => ∑ i, oneFormEquiv X (ξ z) (basis i) •
      (basis.dualBasis i).toContinuousLinearMap) (strip J) :=
    ContDiffOn.sum fun i _ => (hc i).smul contDiffOn_const
  refine h.congr fun z _ => ?_
  ext v
  rw [sum_apply]
  exact (Tensor.evaluation_sum basis _ v).symm

namespace Metric
variable (h : Metric J γ)

open scoped Classical in
def gradient (ξ : SlabField 0 1) (z : Base) :=
  if ht : z.1 ∈ J.carrier then
    spatialGradient (h.positive _ ht) (slice ξ z.1) z.2
  else 0

theorem gradient_eq (ξ : SlabField 0 1) (hz : z ∈ strip J) :
    h.gradient ξ z = spatialGradient (h.positive _ hz.1) (slice ξ z.1) z.2 :=
  dif_pos hz.1

theorem gradient_covector {ξ : Base → One} (hξ : ContDiffOn ℝ ∞ ξ (strip J)) :
    EqOn (h.gradient (covector ξ)) (tensor (gradOne J γ ξ)) (strip J) :=
  fun _ hz => (h.gradient_eq _ hz).trans (spatialGradient_covector hξ hz _)

theorem covector_identity {ξ : Base → One} (hξ : ContDiffOn ℝ ∞ ξ (strip J))
    (hz : z ∈ strip J) (a b : X) :
    bilinear (Dt J.carrier (A J γ) (h.gradient (covector ξ)) z) a b -
      bilinear (h.gradient (Dt J.carrier (A J γ) (covector ξ)) z) a b =
    -(bilinear (h.gradient (covector ξ) z) (A J γ z a) b) +
      value (curl (h.positive _ hz.1) (slice (tensor (K J γ)) z.1) z.2)
        ![a,raised γ ξ z,b] := by
  have he : slice (Dt J.carrier (A J γ) (covector ξ)) z.1 =
      slice (covector (timeOne J γ ξ)) z.1 :=
    funext fun x => Dt_covector hξ (z := (z.1,x)) ⟨hz.1,mem_univ _⟩
  rw [Dt_congr (h.gradient_covector hξ) hz,Dt_tensor (h.gradOne_smooth hξ) hz,
    h.gradient_eq _ hz,he,spatialGradient_covector (h.timeOne_smooth hξ) hz (h.positive _ hz.1),
    h.gradient_covector hξ hz,tensor_apply,tensor_apply,h.curl_K hz]
  exact h.one hξ hz a b

theorem commutator {ξ : SlabField 0 1}
    (hξ : ∀ i j, ContDiffOn ℝ ∞ (fun q => Tensor.components basis 0 1 (ξ q) (i,j)) (strip J))
    (hz : z ∈ strip J) (a b : X) :
    bilinear (Dt J.carrier (A J γ) (h.gradient ξ) z) a b -
      bilinear (h.gradient (Dt J.carrier (A J γ) ξ) z) a b =
    -(bilinear (h.gradient ξ z) (A J γ z a) b) +
      value (curl (h.positive _ hz.1) (slice (tensor (K J γ)) z.1) z.2)
        ![a,raised γ (read ξ) z,b] := by
  simpa only [covector_read] using h.covector_identity (read_smooth hξ) hz a b

theorem christoffel (hz : z ∈ strip J) (a b : X) (i : Fin 2) :
    let N (u v w : X) := bilinear
      (spatial (h.positive _ hz.1) (slice (tensor (K J γ)) z.1) z.2 u) v w
    HasDerivWithinAt (fun t => basis.repr (Γ γ (t,z.2) a b) i)
      (∑ j, (Chart.gram (γ z) basis)⁻¹ i j *
        (N a b (basis j) + N b a (basis j) - N (basis j) a b)) J.carrier z.1 := by
  intro N
  simp only [N,h.spatial_K hz]
  rw [← h.variation_coord hz]
  simp_rw [← Basis.dualBasis_apply]
  exact (basis.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _
    (h.variation_deriv hz a b)

end Metric
end Curvature.Optical.SectionCurl.Commutator
