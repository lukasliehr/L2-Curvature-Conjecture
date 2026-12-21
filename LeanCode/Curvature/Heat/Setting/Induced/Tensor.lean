import Curvature.Heat.Setting.Induced.Basic

/-!
# Simple tensors and the product connection

In `st:heat-b:setting` (5), differentiating the real covector
gives the Levi-Civita derivative. The remaining term is the old
covector times the bundle derivative, including on the
complexified bundle. A scalar may be put on either factor.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {z w : B.Form} {s : B.Section} {U : Set X}

/-- The Levi-Civita derivative of an ordinary real covector, in the identity chart. -/
def _root_.Curvature.Heat.Plane.Comparable.cotangent {c : ℝ} (P : Comparable c)
    (a : X → Fin 2 → ℝ) (x : X) (i j : Fin 2) : ℝ :=
  fderiv ℝ (fun y => a y j) x (axis i) - ∑ k, P.Γ k i j x * a x k

theorem induced_leibniz_on (ho : IsOpen U) {x : X} (hx : x ∈ U)
    {b : X → ℝ} (hb : ContDiffOn ℝ ∞ b U)
    (hz : ∀ k, B.SmoothOn (fun y => z y k) U) (i j : Fin 2) :
    B.induced P (fun y k => (b y : ℂ) • z y k) x i j =
      (b x : ℂ) • B.induced P z x i j + (fderiv ℝ b x (axis i) : ℂ) • z x j := by
  change B.along (B.weight b (fun y => z y j)) x (axis i) - _ = _
  rw [B.leibniz ho hx hb (hz j),induced,cov,smul_sub,Finset.smul_sum]
  simp only [smul_comm (b x : ℂ)]
  abel

theorem induced_leibniz {b : X → ℝ} (hb : ContDiff ℝ ∞ b)
    (hz : B.FormSmooth z) (x : X) (i j : Fin 2) :
    B.induced P (fun y k => (b y : ℂ) • z y k) x i j =
      (b x : ℂ) • B.induced P z x i j + (fderiv ℝ b x (axis i) : ℂ) • z x j :=
  B.induced_leibniz_on P isOpen_univ (mem_univ _) hb.contDiffOn hz i j

theorem induced_weight_on (ho : IsOpen U) {x : X} (hx : x ∈ U)
    {a : X → Fin 2 → ℝ} (ha : ∀ j, ContDiffOn ℝ ∞ (fun y => a y j) U)
    (hs : B.SmoothOn s U) (i j : Fin 2) :
    B.induced P (fun y k => (a y k : ℂ) • s y) x i j =
      (P.cotangent a x i j : ℂ) • s x + (a x j : ℂ) • B.cov s x i := by
  change B.along (B.weight (fun y => a y j) s) x (axis i) - _ = _
  rw [B.leibniz ho hx (ha j) hs,Comparable.cotangent,cov]
  simp only [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,sub_smul,
    Finset.sum_smul,mul_smul]
  abel

theorem induced_weight {a : X → Fin 2 → ℝ}
    (ha : ∀ j, ContDiff ℝ ∞ fun y => a y j) (hs : B.SmoothOn s univ)
    (x : X) (i j : Fin 2) :
    B.induced P (fun y k => (a y k : ℂ) • s y) x i j =
      (P.cotangent a x i j : ℂ) • s x + (a x j : ℂ) • B.cov s x i :=
  B.induced_weight_on P isOpen_univ (mem_univ _) (fun j => (ha j).contDiffOn) hs i j

theorem induced_balanced (a : X → Fin 2 → ℝ) (b : X → ℝ) (s : B.Section) :
    B.induced P (fun y k => ((b y * a y k : ℝ) : ℂ) • s y) =
      B.induced P (fun y k => (a y k : ℂ) • B.weight b s y) := by
  apply congrArg (B.induced P)
  funext y k
  rw [weight,Complex.ofReal_mul,mul_comm,mul_smul]

end Curvature.Heat.Plane.BundleData
