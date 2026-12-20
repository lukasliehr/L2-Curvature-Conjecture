import Curvature.Geometry.ThreeCurvature
import Curvature.Harmonic.RicciFlatSmooth
import Curvature.Harmonic.Chart

/-!
# The local flatness test on a Euclidean coordinate domain

For `st:fd019-2:chart-lengths`, the curvature endomorphism is taken
directly on the domain of the limiting coefficients. The orthonormal
basis can also be used as initial data for radial parallel transport.
-/

open Filter Metric Set Module
open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Flatten

open Chart
open RicciCoordinates (Mat Comparable Region₃ field)

variable {Ω : Region₃} {Λ : ℝ} {g : X → Mat 3} {x : X}

theorem field_quadratic (g : X → Mat 3) (x v : X) :
    field g x v v = v.ofLp ⬝ᵥ g x *ᵥ v.ofLp := by
  simp only [field,RicciCoordinates.form_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem field_positive (hg : Comparable Ω Λ g) (hx : x ∈ Ω) (v : X) (hv : v ≠ 0) :
    0 < field g x v v := by
  rw [field_quadratic]
  exact (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hg.lower))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hg.bounds x hx v).1

theorem initial_frame (hg : Comparable Ω Λ g) (hx : x ∈ Ω) :
    ∃ b : Basis (Fin 3) ℝ X, ∀ i j, field g x (b i) (b j) = if i = j then 1 else 0 :=
  exists_ortho_frame (B := (field g x).toBilinForm) (RicciCoordinates.form_symm (hg.symmetric x hx))
    (field_positive hg hx) (by simp)

theorem metric_on (hg : Comparable Ω Λ g) (hs : ContDiffOn ℝ ∞ g Ω) :
    IsMetricOn (field g) Ω :=
  RicciCoordinates.chart_metric
    ⟨Ω.isOpen,by simpa using contDiffOn_infty.mp hs 2,hg.symmetric,
      fun y hy => (hg.positive y hy).det_pos.ne'⟩ hs

/-- The order of the final two covariant slots is fixed by
`Chart.curvature_apply`. Vanishing holds before lowering the output. -/
theorem flat_of_ricci (hg : Comparable Ω Λ g) (hs : ContDiffOn ℝ ∞ g Ω)
    (hx : x ∈ Ω) (hr : RicciCoordinates.ricci g x = 0) (u v w : X) :
    curvatureOp (christoffel (field g)) x u v w = 0 := by
  have hm := metric_on hg hs
  obtain ⟨b,hb⟩ := initial_frame hg hx
  have hR := RicciCoordinates.Difference.geometric_ricci_zero hg hs hx hr
  have hev (a d c e : X) : (curvature (field g) x).toMultilinearMap ![a,d,c,e] =
      curvatureValue (field g) x a d c e := rfl
  have hc : (curvature (field g) x).toMultilinearMap =
      ThreeCurvature.expression (field g x).toBilinForm 0 0 := by
    apply ThreeCurvature.of_frame b
    · exact hb
    · simp only [hev]
      exact ⟨⟨fun i j k l => curvatureValue_swap_first (field g) x (b i) (b j) (b k) (b l),
        fun i j k l => hm.curvatureValue_swap_last hx (b i) (b j) (b k) (b l)⟩,
        fun i j k l => hm.pair_symmetry hx (b i) (b j) (b k) (b l)⟩
    · intro a d
      have h := hm.ricci_signed (b := b) (ε := fun _ => 1) hx (by simp) hb a d
      simp only [hR,zero_apply,one_mul] at h
      simp only [hev, LinearMap.zero_apply]
      exact h
    · simp
  by_contra hn
  let z := curvatureOp (christoffel (field g)) x u v w
  have he : field g x z z = 0 := by
    change curvatureValue (field g) x u v z w = 0
    rw [← hev]
    rw [hc]
    simp [ThreeCurvature.expression]
  exact (field_positive hg hx z hn).ne he.symm

end Curvature.Harmonic.Flatten
