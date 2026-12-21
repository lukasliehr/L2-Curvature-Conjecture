import Curvature.Einstein.Reduced.Metric

/-!
# The gauge covector and reduced Einstein equation

Definition 27.10 (`st:einstein-a:reduced-def`). The covariant derivative
has the differentiation direction in the first lower slot. The gauge
contraction and the source are defined on arbitrary symmetric first
jets in `Reduced.Jet` and `Reduced.Source`.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)

def C (g : X → Sym 4) (i : Fin 4) (x : X) := gauge (g x) (jet g x) i

def covector (g : X → Sym 4) (x : X) : X →L[ℝ] ℝ :=
  ∑ i, C g i x • EuclideanSpace.proj i

def nablaC (g : X → Sym 4) (x : X) (i j : Fin 4) :=
  fderiv ℝ (C g j) x (axis i) - ∑ k, christoffel (g x) (jet g x) k i j * C g k x

def reducedAt (g : X → Sym 4) (x : X) : Prop :=
  ∀ i j, Chart.ricci (metric g) x (axis i) (axis j) -
    (1/2:ℝ) * (nablaC g x i j + nablaC g x j i) = 0

theorem covector_apply (g : X → Sym 4) (x v : X) :
    covector g x v = ∑ i, C g i x * v i := by
  simp only [covector,sum_apply,smul_apply,smul_eq_mul]
  rfl

theorem covector_axis (g : X → Sym 4) (x : X) (i : Fin 4) :
    covector g x (axis i) = C g i x := by
  simp [covector_apply,axis,mul_ite]

variable {U : Set X} {g : X → Sym 4} {x : X}
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)

include ho hg hd

theorem C_smooth (i : Fin 4) : ContDiffOn ℝ ∞ (C g i) U :=
  polynomial_smooth (p := jet g) (gauge_degree i) hg hd (jet_smooth ho hg)

theorem covector_smooth : ContDiffOn ℝ ∞ (covector g) U :=
  ContDiffOn.sum fun i _ => (C_smooth ho hg hd i).smul contDiffOn_const

theorem christoffel_smooth (k i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => christoffel (g x) (jet g x) k i j) U :=
  polynomial_smooth (p := jet g) (RicciCoordinates.G_degree k i j) hg hd (jet_smooth ho hg)

theorem nablaC_eq (hx : x ∈ U) (i j : Fin 4) :
    nablaC g x i j = Chart.oneFormD (metric g) (covector g) x (axis i) (axis j) := by
  have hc := ((covector_smooth ho hg hd).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he := Chart.hasFDerivAt_eval hc.hasFDerivAt (axis j)
  simp only [covector_axis] at he
  rw [nablaC,Chart.oneFormD_apply,he.fderiv,ContinuousLinearMap.flip_apply,covector_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [christoffel_eq ho hg hd hx,mul_comm]

theorem reduced_iff (hx : x ∈ U) :
    reducedAt g x ↔ ∀ u v : X, Chart.ricci (metric g) x u v =
      (1/2:ℝ) * (Chart.oneFormD (metric g) (covector g) x u v +
        Chart.oneFormD (metric g) (covector g) x v u) := by
  simp only [reducedAt,nablaC_eq ho hg hd hx,sub_eq_zero]
  constructor
  · intro h u v
    let b := RicciCoordinates.basis 4
    let B := Chart.oneFormD (metric g) (covector g) x
    let A : Chart.Form X := (1/2:ℝ) • (B + B.flip)
    have he : Chart.ricci (metric g) x = A := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro i
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro j
      change Chart.ricci (metric g) x (b i) (b j) = A (b i) (b j)
      rw [show b i = axis i from RicciCoordinates.basis_apply i,
        show b j = axis j from RicciCoordinates.basis_apply j]
      exact h i j
    rw [he]
    rfl
  · exact fun h i j => h (axis i) (axis j)

end Curvature.Einstein
