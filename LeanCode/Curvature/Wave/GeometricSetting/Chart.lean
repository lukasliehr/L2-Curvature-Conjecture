import Curvature.Wave.GeometricSetting.Rules
import Curvature.Geometry.ManifoldMetric

/-!
# Identification with the geometric connection

For `st:wave:geometric-setting`, realize the metric as a field of continuous
bilinear forms on the actual product model. The same inverse and Koszul
formula apply to the within-derivative at either time face.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator Matrix ContDiff
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ}

def coordinates (d : ℕ) : Point d ≃ₗ[ℝ] Vec (d+1) where
  toFun p := Fin.cons p.1 p.2.ofLp
  invFun v := (v 0,WithLp.toLp 2 (Fin.tail v))
  left_inv := by intro p; simp
  right_inv := by intro v; simp
  map_add' := by
    intro x y
    funext j
    cases j using Fin.cases <;> rfl
  map_smul' := by
    intro r x
    funext j
    cases j using Fin.cases <;> rfl

theorem coordinates_axis (i : Fin (d+1)) :
    coordinates d (Mixed.slabAxis i) = Pi.single i 1 := by
  funext j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [coordinates,Pi.single_apply,Sobolev.axis,Ne.symm (Fin.succ_ne_zero _)]

private def bilinear (G : Mat (d+1)) : Chart.Form (Point d) :=
  let B := (pair G).compl₁₂ (coordinates d).toLinearMap (coordinates d).toLinearMap
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

def formMap (d : ℕ) : Mat (d+1) →L[ℝ] Chart.Form (Point d) :=
  LinearMap.toContinuousLinearMap {
    toFun := bilinear
    map_add' := by
      intro G H
      refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      change pair (G+H) (coordinates d x) (coordinates d y) =
        pair G (coordinates d x) (coordinates d y) + pair H (coordinates d x) (coordinates d y)
      rw [pair_apply,add_mulVec,dotProduct_add,pair_apply,pair_apply]
    map_smul' := by
      intro r G
      refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      change pair (r • G) (coordinates d x) (coordinates d y) =
        r * pair G (coordinates d x) (coordinates d y)
      rw [pair_apply,smul_mulVec,dotProduct_smul,smul_eq_mul,pair_apply] }

theorem formMap_apply (G : Mat (d+1)) (v w : Point d) :
    formMap d G v w = pair G (coordinates d v) (coordinates d w) := rfl

theorem formMap_axis (G : Mat (d+1)) (i j : Fin (d+1)) :
    formMap d G (Mixed.slabAxis i) (Mixed.slabAxis j) = G i j := by
  simp [formMap_apply,pair_apply,coordinates_axis]

/-- Every bilinear chart field is recovered from exactly the time-first
coordinates used in the wave derivatives. -/
theorem formMap_coordinates (A : Chart.Form (Point d)) :
    formMap d (Matrix.of fun i j => A (Mixed.slabAxis i) (Mixed.slabAxis j)) = A := by
  let b := (Pi.basisFun ℝ (Fin (d+1))).map (coordinates d).symm
  have hb (i : Fin (d+1)) : b i = Mixed.slabAxis i := by
    apply (coordinates d).injective
    simp [b,coordinates_axis,Pi.basisFun_apply]
  let B := formMap d (Matrix.of fun i j => A (Mixed.slabAxis i) (Mixed.slabAxis j))
  have he : B.toBilinForm = A.toBilinForm := by
    refine b.ext fun i => b.ext fun j => ?_
    change B (b i) (b j) = A (b i) (b j)
    rw [hb,hb]
    exact formMap_axis _ _ _
  exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y =>
    DFunLike.congr_fun (DFunLike.congr_fun he x) y

theorem formMap_lower {G : Mat (d+1)} (hs : G.IsSymm) (v : Point d) (i : Fin (d+1)) :
    formMap d G v (Mixed.slabAxis i) = lower G (coordinates d v) i := by
  rw [formMap_apply,pair_swap hs,pair_apply,coordinates_axis]
  simp [lower]

theorem formMap_invertible {G : Mat (d+1)} (h : Lorentz G) :
    (formMap d G).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v huv
  apply (coordinates d).injective
  rw [← raise_lower h (coordinates d u),← raise_lower h (coordinates d v)]
  apply congrArg (raise G)
  funext i
  rw [← formMap_lower h.symm,← formMap_lower h.symm,huv]

theorem formMap_inverse {G : Mat (d+1)} (h : Lorentz G) (A : Point d →L[ℝ] ℝ) :
    coordinates d ((formMap d G).inverse A) = raise G (fun i => A (Mixed.slabAxis i)) := by
  rw [← raise_lower h (coordinates d ((formMap d G).inverse A))]
  apply congrArg (raise G)
  funext i
  rw [← formMap_lower h.symm,(formMap_invertible h).self_apply_inverse]

variable (M : CoordinateMetric d) {p : Point d}

def field (q : Point d) := formMap d (M.g q)

theorem field_smooth : ContDiffOn ℝ ∞ M.field M.domain.carrier :=
  (formMap d).contDiff.comp_contDiffOn M.smooth.joint

theorem chart_metric : Chart.IsMetricOn M.field (interior M.domain.carrier) :=
  ⟨isOpen_interior,M.field_smooth.mono interior_subset,
    fun q hq u v => pair_swap (M.lorentz q (interior_subset hq)).symm
      (coordinates d u) (coordinates d v),
    fun q hq => formMap_invertible (M.lorentz q (interior_subset hq))⟩

theorem field_derivative (hp : p ∈ M.domain.carrier) (i j k : Fin (d+1)) :
    fderivWithin ℝ M.field M.domain.carrier p (Mixed.slabAxis i)
      (Mixed.slabAxis j) (Mixed.slabAxis k) = M.domain.derivative i M.g p j k := by
  have he : M.domain.derivative i M.field p = formMap d (M.domain.derivative i M.g p) :=
    (((M.smooth 1).has hp i).clm (formMap d)).eq hp
  rw [← CoordinateDomain.derivative_of_fderivWithin hp
    (M.field_smooth.differentiableOn (by simp) _ hp),he,formMap_axis]

theorem connection_within (hp : p ∈ M.domain.carrier) (i j k : Fin (d+1)) :
    coordinates d ((M.field p).inverse (Chart.koszul
      (fderivWithin ℝ M.field M.domain.carrier p) (Mixed.slabAxis i) (Mixed.slabAxis j))) k =
        M.Γ p i k j := by
  rw [show M.field p = formMap d (M.g p) from rfl,formMap_inverse (M.lorentz p hp),raise,
    mulVec_apply_eq_sum,M.christoffel,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Chart.koszul_apply,M.field_derivative hp]
  ring

theorem connection_interior (hp : p ∈ interior M.domain.carrier) (i j k : Fin (d+1)) :
    coordinates d (Chart.christoffel M.field p (Mixed.slabAxis i) (Mixed.slabAxis j)) k =
      M.Γ p i k j := by
  have he := M.connection_within (interior_subset hp) i j k
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)] at he
  exact he

end Curvature.Wave.CoordinateMetric
