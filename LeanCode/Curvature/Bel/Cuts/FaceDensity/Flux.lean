import Curvature.Bel.Cuts.FaceDensity.Natural
import Curvature.Bel.BoundaryAlgebra
import Curvature.Bel.Region

/-!
# Signed flux at a closed cut face

In `st:fd021-1:face-density` the domain lies on the nonnegative
side of the defining function. A vector with negative defining
partial selects the outward orientation. The proof uses the
actual Lorentzian volume form and the Cartesian metric determinant.
-/

open Filter Set Matrix Module
open scoped Matrix ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts

open BoundaryAlgebra
open Sobolev (axis)

private theorem dim : finrank ℝ ChartPoint = 4 := by
  rw [Einstein.spacetime.toLinearEquiv.finrank_eq]
  simp [Einstein.X,Sobolev.Domain]

theorem insertion_weight (L : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint)
    (D : ChartPoint →L[ℝ] ChartPoint) :
    weight L (-D (1,0)) (fun k => D (0,axis k)) =
      Real.sqrt |(LinearMap.BilinForm.toMatrix Region.basis L.toLinearMap).det| * |D.det| := by
  let v : Slot → ChartPoint := D ∘ Region.basis
  have he : v = Fin.cons (D (1,0)) (fun k => D (0,axis k)) := by
    funext j
    cases j using Fin.cases <;> simp [v,Region.basis_zero,Region.basis_succ]
  have hD : Region.basis.toMatrix v = LinearMap.toMatrix Region.basis Region.basis D.toLinearMap := by
    ext i j
    simp [Basis.toMatrix_apply,LinearMap.toMatrix_apply,v]
  rw [show -D (1,0) = (-1:ℝ) • D (1,0) by simp,weight_smul L dim,abs_neg,abs_one,one_mul]
  unfold weight
  dsimp only
  rw [← he,gram_matrix L Region.basis,hD,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix]
  rw [show ∀ x y : ℝ, x * y * x = y * x^2 from fun x y => by ring,
    abs_mul,abs_of_nonneg (sq_nonneg D.toLinearMap.det),Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq_eq_abs]

namespace Level.Param

variable {P : Level 3 ChartPoint} (C : P.Param) {y : ChartSpace}

def normalColumn (y : ChartSpace) := fderiv ℝ C.e (0,y) (1,0)
def tangent (y : ChartSpace) (k : Spatial) := fderiv ℝ C.e (0,y) (0,axis k)

theorem derivative (hy : y ∈ C.Y) (v : ChartPoint) :
    fderiv ℝ (P.f) (C.X y) (fderiv ℝ C.e (0,y) v) = v.1 := by
  have hm := C.zero_mem hy
  have hd := (C.smooth.contDiffAt (C.e.open_source.mem_nhds hm)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (P.f) (C.e (0,y)) :=
    ((P.smooth).contDiffAt ((P.openW).mem_nhds (P.zeros (C.X_level hy)))).differentiableAt
      (by simp)
  let A := ContinuousLinearMap.fst ℝ ℝ ChartSpace
  have he : P.f ∘ C.e =ᶠ[𝓝 ((0:ℝ),y)] A :=
    (C.e.open_source.eventually_mem hm).mono fun _ hz => C.level _ hz
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(hc.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,A.hasFDerivAt.fderiv] at hh
  exact DFunLike.congr_fun hh v

theorem derivative_surjective (hy : y ∈ C.Y) :
    Function.Surjective (fderiv ℝ C.e (0,y)) := by
  have hm := C.zero_mem hy
  have hd := (C.smooth.contDiffAt (C.e.open_source.mem_nhds hm)).differentiableAt (by simp)
  have hi := (C.inverse.contDiffAt
    (C.e.open_target.mem_nhds (C.e.map_source hm))).differentiableAt (by simp)
  have he : C.e.symm ∘ C.e =ᶠ[𝓝 ((0:ℝ),y)] id :=
    (C.e.open_source.eventually_mem hm).mono fun _ hz => C.e.left_inv hz
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hi hd,fderiv_id] at hh
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ C.e (0,y)).toLinearMap) rfl).mp
    (ContinuousLinearMap.leftInverse_of_comp hh).injective

theorem span_tangent (hy : y ∈ C.Y) :
    Submodule.span ℝ (range (C.tangent y)) =
      LinearMap.ker (fderiv ℝ (P.f) (C.X y)).toLinearMap := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact C.derivative hy (0,axis k)
  · intro v hv
    obtain ⟨⟨t,z⟩,rfl⟩ := C.derivative_surjective hy v
    have ht : t = 0 := (C.derivative hy (t,z)).symm.trans hv
    subst t
    let A := (fderiv ℝ C.e (0,y)).comp (ContinuousLinearMap.inr ℝ ℝ ChartSpace)
    change A z ∈ _
    rw [← Sobolev.sum_coord_axis z,map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))

/-- The formula only uses the values on the face. The lowering map L
is the one determined by the Lorentzian metric at the chosen point. -/
theorem signed_det (hy : y ∈ C.Y) (L : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint)
    (o : Orientation ℝ ChartPoint Slot) (hs : ∀ u v, L u v = L v u)
    (X J : ChartPoint) (V : ChartPoint → ChartPoint)
    (hx : fderiv ℝ (P.f) (C.X y) X < 0)
    (hv : V (C.X y) = Real.sqrt |(LinearMap.BilinForm.toMatrix Region.basis L.toLinearMap).det| • J) :
    signedDensity L o X J (C.tangent y) = -fderiv ℝ P.f (C.X y) (V (C.X y)) * |(fderiv ℝ C.e (0,y)).det| := by
  let W := L.symm (fderiv ℝ (P.f) (C.X y)).toLinearMap
  have hw : L W = (fderiv ℝ (P.f) (C.X y)).toLinearMap := L.apply_symm_apply _
  have hn : L W (-C.normalColumn y) = -1 := by
    rw [hw,map_neg]
    exact congrArg Neg.neg (C.derivative hy (1,0))
  have he := (BoundaryAlgebra.signed_density L o dim X J W (-C.normalColumn y) (C.tangent y)
    (by rw [hw]; exact C.span_tangent hy) hn hs).1 (by rwa [hw])
  have ha : weight L (-C.normalColumn y) (C.tangent y) =
      Real.sqrt |(LinearMap.BilinForm.toMatrix Region.basis L.toLinearMap).det| * |(fderiv ℝ C.e (0,y)).det| := by
    exact insertion_weight L (fderiv ℝ C.e (0,y))
  rw [he,ha,hs J W,hw,hv,map_smul,smul_eq_mul]
  change -(fderiv ℝ (P.f) (C.X y) J) * _ = _
  ring

theorem signed {ι : Type*} [Fintype ι] {d : Data ι} {i : ι} (C : FaceChart d i)
    (hy : y ∈ C.Y) (L : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint)
    (o : Orientation ℝ ChartPoint Slot) (hs : ∀ u v, L u v = L v u)
    (X J : ChartPoint) (V : ChartPoint → ChartPoint)
    (hx : fderiv ℝ (d.f i) (C.X y) X < 0)
    (hv : V (C.X y) = Real.sqrt |(LinearMap.BilinForm.toMatrix Region.basis L.toLinearMap).det| • J) :
    signedDensity L o X J (C.tangent y) = -d.action i V (C.X y) * C.density y := by
  rw [C.density_eq]
  exact C.signed_det hy L o hs X J V hx hv

end Level.Param
end Curvature.Bel.Cuts
