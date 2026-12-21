import Curvature.Calculus.IntrinsicPolynomials.Multi
import Curvature.Geometry.RicciCoordinates

/-!
# Covariant jets in arbitrary Cartesian coordinates

The full coordinate Ricci expression contains two derivatives of
Christoffel symbols and two quadratic contractions. No harmonic
condition is used. At each subsequent order the derivative adds the
first slot and the connection acts on every previous slot.

See `st:fd190-1:intrinsic-polynomials`.
-/

open Filter Module Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Calculus.IntrinsicPolynomials

open ProductDerivative (Index X Field Coeff Word Factor Component Expression Term HasExpansion
  Data coefficient step ordered total)
open Harmonic.ExteriorChart.Orders (Base covariant covariant_expansion connection_expansion
  correction connection finite_sum sub)
open RicciCoordinates (axis part field)
open Chart (covJet covTwo christoffel)

variable {O : Set X} {g k : Field} {x : X} {d : ℕ}

def ricciEntry : Base := fun i j g _ x => RicciCoordinates.ricci g x i j

theorem ricci_expansion (i j : Index) : HasExpansion 2 1 (ricciEntry i j) := by
  have h₁ := finite_sum fun p => (connection_expansion p i j).differentiate p
  have h₂ := finite_sum fun p => (connection_expansion p p j).differentiate i
  have h₃ := finite_sum fun p => finite_sum fun b =>
    (connection_expansion p p b).mul (connection_expansion b i j)
  have h₄ := finite_sum fun p => finite_sum fun b =>
    (connection_expansion p i b).mul (connection_expansion b p j)
  exact sub ((sub h₁ h₂).add (h₃.mono (by decide : 1 ≤ 2))) (h₄.mono (by decide : 1 ≤ 2))

theorem metric (h : Data O g k) : RicciCoordinates.Metric₂ g O :=
  ⟨h.openSet,h.metric.of_le (by simpa using
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
    fun _ hx => Matrix.isHermitian_iff_isSymm.mp (h.positive _ hx).isHermitian,
    fun _ hx => (h.positive _ hx).det_pos.ne'⟩

private theorem slot (B : X [×d]→L[ℝ] ℝ) (u : Fin d → Index) (i : Fin d) (w : X) :
    B (Function.update (axis ∘ u) i w) =
      ∑ b, w b * B (axis ∘ Function.update u i b) := by
  let L := B.toMultilinearMap.toLinearMap (axis ∘ u) i
  have he := congrArg L ((RicciCoordinates.basis 3).sum_repr w)
  simp only [map_sum,map_smul,smul_eq_mul,RicciCoordinates.basis_repr,RicciCoordinates.basis_apply] at he
  rw [← show L w = B (Function.update (axis ∘ u) i w) from rfl,← he]
  exact Finset.sum_congr rfl fun b _ => by rw [Function.comp_update]; rfl

theorem jets (h : Data O g k) (U : Base) (A : X → X [×2]→L[ℝ] ℝ)
    (hs : ContDiffOn ℝ ∞ A O)
    (he : ∀ i j x, x ∈ O → U i j g k x = A x ![axis i,axis j])
    (a : ℕ) (I : Fin (2+a) → Index) (hx : x ∈ O) :
    covariant U a I g k x = covJet (christoffel (field g)) A a x (axis ∘ I) := by
  induction a generalizing x with
  | zero =>
    have hv : ![axis (I 0),axis (I 1)] = axis ∘ I := by funext i; fin_cases i <;> rfl
    exact (he _ _ x hx).trans (by rw [hv]; rfl)
  | succ a ih =>
    let T := covJet (christoffel (field g)) A a
    let u := Fin.tail I
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2+a) => X) ℝ (axis ∘ u)
    have hT : ContDiffOn ℝ ∞ T O := Chart.contDiffOn_covJet h.openSet
      (RicciCoordinates.chart_metric (metric h) h.metric).smooth_christoffel hs a
    have hd := ((hT.contDiffAt (h.openSet.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hh : covariant U a u g k =ᶠ[𝓝 x] L ∘ T :=
      (h.openSet.eventually_mem hx).mono fun _ hz => ih u hz
    rw [covariant,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,step,part,
      hh.fderiv_eq (𝕜 := ℝ),(L.hasFDerivAt.comp x hd).fderiv,
      Chart.covJet_succ,Chart.covDeriv_apply]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    change _ = T x (Function.update (axis ∘ u) i
      (christoffel (field g) x (axis (I 0)) (axis (u i))))
    rw [slot]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih _ hx,connection,RicciCoordinates.Γ_chart (metric h) h.metric hx]

end Curvature.Calculus.IntrinsicPolynomials
