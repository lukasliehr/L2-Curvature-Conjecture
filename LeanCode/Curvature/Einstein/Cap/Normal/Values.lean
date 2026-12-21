import Curvature.Einstein.Cap.Normal.Chart
import Curvature.Einstein.Cap.Normal.Pull

/-!
# Metric values and vacuum in the open normal chart

The pullback agrees with the supplied spacetime metric on the
given half. At the face its time row is fixed, and the spatial block
is the Gram matrix of the prescribed spatial label vectors.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap.Normal.ChartData

open Sobolev (axis)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    {ε : ℝ} {A : Face N M ε} {p : N} (c : ChartData A p) {x : X}

def G : X → Sym 4 := pulled c.H c.Z

theorem smooth_G : ContDiffOn ℝ ∞ c.G c.Z.source :=
  smooth_pulled c.rep.metric c.smooth c.maps

theorem units : MapsTo c.G c.Z.source Einstein.regular :=
  regular_pulled c.rep.metric c.smooth c.inverse c.maps

theorem transport : Chart.MetricPullbackOn c.Z (metric c.G) c.H c.Z.source c.Z.source c.U :=
  pullback c.rep.metric c.smooth c.inverse c.maps

theorem lorentzian (hx : x ∈ c.Z.source) :
    ∃ b : Basis (Fin 4) ℝ X, Observer.LorentzFrame (metric c.G x).toBilinForm b 0 := by
  obtain ⟨P,hP⟩ := c.congruent _ (c.maps hx)
  obtain ⟨L,hL⟩ := c.transport.invertible hx
  obtain ⟨D,hD⟩ := chartD_invertible R c.rep.source
  obtain ⟨b,hb⟩ := A.metric.frame (A.j p)
  let e := finCongr (show finrank ℝ X = 4 by simp [X,Sobolev.Domain])
  let B := b.reindex e
  have hB : Observer.LorentzFrame (A.g (A.j p)).toBilinForm B 0 := by
    intro i j
    have he : e ⟨0, by simp [X,Sobolev.Domain]⟩ = (0 : Fin 4) := rfl
    unfold B
    rw [Basis.reindex_apply,Basis.reindex_apply,hb]
    simp only [Equiv.apply_eq_iff_eq,Equiv.symm_apply_eq,he]
  let F := (D.toLinearEquiv.trans P.symm).trans L.symm.toLinearEquiv
  have hF (i : Fin 4) :
      P (fderiv ℝ c.Z x (F (B i))) = chartD R (A.j p) (A.j p) (B i) := by
    rw [← hL]
    change P (L (L.symm (P.symm (D (B i))))) = _
    rw [L.apply_symm_apply,P.apply_symm_apply]
    exact DFunLike.congr_fun hD (B i)
  refine ⟨B.map F,fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,Basis.map_apply,Basis.map_apply,
    c.transport.metric x hx,hP,hF,hF,chartMetric_map R A.g c.rep.source]
  exact hB i j

theorem center : c.Z 0 = extChartAt R (A.j p) (A.j p) := by
  rw [c.expr,polynomial_center]

theorem pull (hx : x ∈ c.Z.source) (ht : x 0 ≤ 0) (u v : X) :
    metric c.G x u v =
      chartMetric R A.g (A.j p) (c.Z x) (fderiv ℝ c.Z x u) (fderiv ℝ c.Z x v) := by
  rw [c.transport.metric x hx,c.rep.agrees (show c.Z x ∈ _ from ⟨c.target x hx ht,c.maps hx⟩)]

theorem vacuum (hx : x ∈ c.Z.source) (ht : x 0 ≤ 0) :
    Chart.ricci (metric c.G) x = 0 := by
  ext u v
  rw [c.transport.ricci_map hx]
  obtain ⟨q,hq,he⟩ := (extChartAt R (A.j p)).surjOn (c.target x hx ht)
  have hU := c.maps hx
  rw [← he] at hU ⊢
  obtain ⟨w,hw⟩ := (chartD_invertible R hq).surjective (fderiv ℝ c.Z x u)
  obtain ⟨z,hz⟩ := (chartD_invertible R hq).surjective (fderiv ℝ c.Z x v)
  rw [← hw,← hz,← A.metric.toSmoothMetric.ricciValue_on A.atlas c.rep hq hU,
    SmoothMetric.ricciValue,A.vacuum]
  rfl

theorem face (ht : x 0 = 0) : c.Z x = position A p (spacePart x) := by
  rw [c.expr,polynomial_face A p c.H ht]

theorem at_label (hx : x ∈ c.Z.source) (ht : x 0 = 0) :
    MetricRepresentative R A.g (A.j p) (A.j (label p (spacePart x))) c.H c.U := by
  refine ⟨c.label_source _ hx,?_,c.rep.metric,c.rep.agrees⟩
  rw [← show c.Z x = extChartAt R (A.j p) (A.j (label p (spacePart x))) from c.face ht]
  exact c.maps hx

theorem normal (hx : x ∈ c.Z.source) (ht : x 0 = 0) :
    fderiv ℝ c.Z x (axis 0) = -ε • unitVector A p (spacePart x) := by
  have hd := (c.transport.contDiffAt hx).differentiableAt (by simp)
  rw [c.expr] at hd ⊢
  exact poly_normal hd ht

theorem time (hx : x ∈ c.Z.source) (ht : x 0 = 0) : (c.G x).val 0 0 = -1 := by
  have C := c.at_label hx ht
  rw [← metric_axis,c.transport.metric _ hx,c.normal hx ht,c.face ht,
    map_smul (c.H _),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  unfold unitVector position
  rw [Function.comp_apply,Function.comp_apply,C.eval C.source C.mem,A.unit]
  rcases A.sign with h|h <;> rw [h] <;> norm_num

variable [IsManifold S ∞ N]

theorem tangential_deriv (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i : Fin 3) :
    fderiv ℝ c.Z x (axis i.succ) =
      chartD R (A.j p) (A.j (label p (spacePart x)))
        (mfderiv S R A.j (label p (spacePart x)) (labelVector p (spacePart x) i)) := by
  have hd := (c.transport.contDiffAt hx).differentiableAt (by simp)
  have hd' := c.label_source x hx
  rw [c.expr] at hd ⊢
  rw [← spacetime_space,spacetime_apply,polynomial,poly_space hd ht,
    position_deriv (c.labels x hx) hd']
  rfl

theorem cross (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i : Fin 3) :
    (c.G x).val 0 i.succ = 0 := by
  have C := c.at_label hx ht
  rw [← metric_axis,c.transport.metric _ hx,c.normal hx ht,c.tangential_deriv hx ht,
    c.face ht,map_smul (c.H _),smul_apply]
  unfold unitVector position
  rw [Function.comp_apply,Function.comp_apply,C.eval C.source C.mem,A.normal,smul_zero]

theorem tangential (hx : x ∈ c.Z.source) (ht : x 0 = 0) (i j : Fin 3) :
    (c.G x).val i.succ j.succ = component A.h p x i j := by
  have C := c.at_label hx ht
  rw [← metric_axis,c.transport.metric _ hx,c.tangential_deriv hx ht,
    c.tangential_deriv hx ht,c.face ht,position,Function.comp_apply,Function.comp_apply,
    C.eval C.source C.mem]
  rfl

theorem space (hx : x ∈ c.Z.source) (ht : x 0 = 0) : (spatial (c.G x).val).PosDef := by
  let L := mfderiv S S (label p) (spacePart x)
  let B := pullForm (E := Space) L (A.h (label p (spacePart x)))
  let b := RicciCoordinates.basis 3
  have he : spatial (c.G x).val = Chart.gram B b := by
    ext i j
    rw [Chart.gram_apply,show b i = axis i from RicciCoordinates.basis_apply i,
      show b j = axis j from RicciCoordinates.basis_apply j]
    exact c.tangential hx ht i j
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Einstein.symm (c.G x)).submatrix Fin.succ
  · intro w hw
    rw [he,star_trivial,Chart.gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    apply A.positive
    exact (map_ne_zero_iff _ (label_injective p (c.labels x hx))).mpr
      ((map_ne_zero_iff _ b.equivFun.symm.injective).mpr hw)

end Curvature.Einstein.Cap.Normal.ChartData
