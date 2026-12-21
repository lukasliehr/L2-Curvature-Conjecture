import Curvature.Registration.MatchedData.Points

/-!
# Differentials of the reference coordinates through the cap

For st:fd034-2:graph-metric the inverse chart is smooth only on its
actual side. Unique differentiability there suffices for both inverse
identities. The time column is normalized only on the comparison box.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A" => 𝓘(ℝ,Model)

namespace CapReference
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ) {q : M} {z : Target}


theorem coord_within (hz : z ∈ R.y.target) (v : Target) :
    mvfderiv I R.y.toFun (R.y.invFun z) (capParamD I R.y z v) = v := by
  have H := mfderiv_comp_mfderivWithin z
    ((R.smooth.contMDiffAt (R.source_open.mem_nhds (R.y.map_target' hz))).mdifferentiableAt
      (by simp))
    ((R.inverse_smooth _ hz).mdifferentiableWithinAt (by simp))
    (R.target_unique z hz).uniqueMDiffWithinAt
  have he : EqOn (R.y.toFun ∘ R.y.invFun) id R.y.target := fun _ h => R.y.right_inv' h
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr he (he hz),
    fderivWithin_id (R.target_unique z hz)] at H
  exact (DFunLike.congr_fun H v).symm

theorem coords_invertible (hq : q ∈ R.y.source) : (mvfderiv I R.y.toFun q).IsInvertible := by
  have hs : Function.Surjective (mvfderiv I R.y.toFun q) := by
    intro w
    have H := R.coord_within (R.y.map_source' hq) w
    rw [R.y.left_inv' hq] at H
    exact ⟨_,H⟩
  let L := mvfderiv I R.y.toFun q
  letI := tangent_finite I q
  have hd : finrank ℝ (TangentSpace I q) = finrank ℝ Target := by
    rw [tangent_finrank, R.dimension]; simp
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hd).mpr hs
  letI : T2Space (TangentSpace I q) := inferInstanceAs (T2Space E)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem inverse_coord (hq : q ∈ R.y.source) (v : TangentSpace I q) :
    capParamD I R.y (R.y.toFun q) (mvfderiv I R.y.toFun q v) = v := by
  have H := R.coord_within (R.y.map_source' hq) (mvfderiv I R.y.toFun q v)
  rw [R.y.left_inv' hq] at H
  exact (R.coords_invertible hq).injective H

theorem coord_metric (hq : q ∈ R.y.source) (v w : TangentSpace I q) :
    R.G (R.y.toFun q) (mvfderiv I R.y.toFun q v) (mvfderiv I R.y.toFun q w) = g q v w := by
  rw [R.G_apply,R.inverse_coord hq,R.inverse_coord hq,R.y.left_inv' hq]

theorem coord_time (hq : q ∈ R.y.source) (v : TangentSpace I q) :
    mvfderiv I R.y.toFun q v 0 = mvfderiv I τ q v := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
  have he : L ∘ R.y.toFun =ᶠ[𝓝 q] τ := (R.source_open.eventually_mem hq).mono R.time
  have hd := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ L.differentiableAt.mdifferentiableAt
    ((R.smooth.contMDiffAt (R.source_open.mem_nhds hq)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,L.fderiv] at hd
  exact DFunLike.congr_fun hd v

theorem coord_space (hq : q ∈ R.y.source) (v : TangentSpace I q) :
    mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q v =
      Einstein.spacePart (mvfderiv I R.y.toFun q v) := by
  have H := mfderiv_comp_apply q spaceProjection.differentiableAt.mdifferentiableAt
    ((R.smooth.contMDiffAt (R.source_open.mem_nhds hq)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv,spaceProjection.fderiv] at H
  exact H

theorem coord_normal (hq : q ∈ R.y.source) (hz : R.y.toFun q ∈ p.Q) :
    mvfderiv I R.y.toFun q (normal I g τ q) = (lapse I g τ q)⁻¹ • axis 0 := by
  have H := R.coord_within (R.y.map_source' hq) (axis 0)
  rw [R.time_column _ hz,R.y.left_inv' hq,map_smul] at H
  exact (inv_smul_eq_iff₀ (lapse_pos (R.timelike q)).ne').mpr H.symm |>.symm

theorem space_normal (hq : q ∈ R.y.source) (hz : R.y.toFun q ∈ p.Q) :
    mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q (normal I g τ q) = 0 := by
  rw [R.coord_space hq,R.coord_normal hq hz,← Einstein.spacetime_time,← map_smul]
  change Einstein.spacePart (Einstein.point _ _) = _
  rw [Einstein.spacePart_point]
  simp

theorem spatial_norm (hq : q ∈ R.y.source) (hz : R.y.toFun q ∈ p.Q)
    (v : TangentSpace I q) (hv : mvfderiv I τ q v = 0) :
    p.M⁻¹ * ‖mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q v‖ ^ 2 ≤ g q v v ∧
    g q v v ≤ p.M * ‖mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q v‖ ^ 2 := by
  have H := R.compare _ hz (Einstein.spacePart (mvfderiv I R.y.toFun q v))
  have he := Einstein.point_spacePart (mvfderiv I R.y.toFun q v)
  rw [R.coord_time hq,hv] at he
  rw [he,R.coord_metric hq] at H
  rw [R.coord_space hq]
  exact H

end CapReference
end Curvature.Registration
