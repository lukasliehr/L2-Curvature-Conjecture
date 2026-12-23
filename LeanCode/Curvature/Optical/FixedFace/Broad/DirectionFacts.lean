import Curvature.Optical.AngularGeometry.ChartRestriction
import Curvature.Optical.FixedFace.Broad.Direction
import Curvature.Optical.PhaseSlab.RoundHessian

/-!
# The assertions in the definition of a face and direction

`st:fd114-1:face`. The map `φ_z` takes values on the level z and has `∂_tφ_z = nL`. The metrics of
the cuts are comparable with the flat one and `1/2 ≤ n ≤ 1`. The fields of the increasing phase are
those of U at every angle, so `W = d_ωV[v]` and `p = d_ωb[v]`, and `C` and `Z` are the restrictions
of the full derivatives. The square sum of `|DW|_obs` has half the weight on `L` and `B`, and
`r ≤ h`.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.FaceDirection

open Angular (Sphere ChartPlane planeAt)
open AngularGeometry (ChartNorm PositivePhase Representative one two)
open Bel (ChartPoint ChartSpace)
open Bel.Null (Index)
open Cylinder (Base domain)
open Dispersive (angularD)
open PhaseSlab (vsize)
open Sharp (X)

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

theorem opposite : I.coords.Opposite I.wave I.θ := I.toSlabInputs.chart_opposite I.σ I.a

section Face

variable {y : Base} (hy : y ∈ domain s)
include hy

/-- The image of `φ_z` is the level z of `U = εu_ε`. -/
theorem point_level : I.σ.val * I.u I.σ ((I.point y).1,(I.point y).2,I.θ) = I.level :=
  I.coords.level y.1 hy.1 (I.level,y.2)

/-- `∂_tφ_z = (nL)∘φ_z`. -/
theorem point_time : fderivWithin ℝ I.point (domain s) y (1,0) =
    I.slab.n (I.point y) • I.wave.L (I.point y) I.θ := by
  rw [I.opposite.L (I.point_maps hy)]
  exact I.coords.faceIn_time I.level (full I.slab) hy

/-- The metric `γ_t` of the cut in the coordinates y. -/
theorem leaf_metric (w w' : X) : (I.leaf.P y.1).g y.2 w w' =
    I.slab.g (I.point y) (fderiv ℝ (I.coords.Φ y.1) (I.level,y.2) (0,w))
      (fderiv ℝ (I.coords.Φ y.1) (I.level,y.2) (0,w')) :=
  (Projection.slope_metric I.coords I.level (full I.slab) hy w w').symm

/-- `K⁻¹e ≤ γ_t ≤ Ke`. -/
theorem leaf_bounds (w : X) : K⁻¹ * ‖w‖ ^ 2 ≤ (I.leaf.P y.1).g y.2 w w ∧
    (I.leaf.P y.1).g y.2 w w ≤ K * ‖w‖ ^ 2 := by
  have h := I.coords.comparable y.1 hy.1 (I.level,y.2) (0,w)
  rw [zero_pow two_ne_zero,zero_add] at h
  rw [I.leaf_metric hy]
  exact h

/-- `1/2 ≤ n ≤ 1`. -/
theorem lapse_bounds : I.slab.n (I.point y) ∈ Icc (1/2:ℝ) 1 := I.leaf.lapse y hy

end Face

/-! ### Norms -/

/-- The norms with `n dt dA_t` are those of the density `J_t n` for `dt dy`. -/
theorem measure_eq : AngularGeometry.weighted s I.leaf.weight = I.leaf.ν := I.leaf.weighted_eq

/-- The condition `raySize` reads `r ≤ h`. -/
theorem raySum_le : I.raySum ≤ ENNReal.ofReal h := (I.toBroadInputs.face I.σ I.a I.level).rays

variable {m m' : TurnLength} (A : Set Base) (N : ChartNorm)

/-- The norms are monotone in the magnitudes. -/
theorem norm_mono (hm : ∀ q ∈ Lapse.slab s, I.length m q ≤ I.length m' q) :
    I.norm A N m ≤ I.norm A N m' := by
  refine N.mono fun y hy => indicator_le_indicator ?_
  have hy' : y ∈ domain s := hy
  rw [magnitude,magnitude,indicator_of_mem hy',indicator_of_mem hy']
  exact ENNReal.ofReal_le_ofReal (hm _ (I.point_maps hy'))

/-- The restriction to a part of the face does not increase the norms. -/
theorem norm_restrict : I.norm A N m ≤ I.norm univ N m := by
  rw [norm,norm,indicator_univ]
  exact N.restriction_le A

/-- For a set measurable in the completion of `dt dy` all Borel representatives give the same norms
as the set. -/
theorem norm_representative {A A' : Set Base} (hA : Representative s A A') :
    I.norm A' N m = I.norm A N m := N.congr (indicator_ae_eq_of_ae_eq_set hA.ae_eq)

section Lengths

variable {y : Base} (hy : y ∈ domain s)
include hy

/-- The lengths of the list `𝓕` on the face are the sizes of the fields of the increasing phase. -/
theorem first_length (i : Fin 7) : I.leaf.length (I.first i) y =
    ![I.wave.size (I.point y) I.θ (two (I.wave.jet (I.point y) I.θ).chi),
      I.wave.size (I.point y) I.θ (one (I.wave.jet (I.point y) I.θ).zeta),
      I.wave.size (I.point y) I.θ (one (I.wave.jet (I.point y) I.θ).kappa),
      I.wave.size (I.point y) I.θ (one (I.wave.jet (I.point y) I.θ).U),
      |(I.wave.jet (I.point y) I.θ).d|,|(I.wave.jet (I.point y) I.θ).nu|,
      I.wave.size (I.point y) I.θ (two (I.wave.jet (I.point y) I.θ).eta)] i := by
  have hs := full I.slab
  fin_cases i
  · exact (I.opposite.size_chi I.level hs hy).symm
  · exact (I.opposite.size_zeta I.level hs hy).symm
  · exact (I.opposite.size_kappa I.level hs hy).symm
  · exact (I.opposite.size_kappaBar I.level hs hy).symm
  · exact (I.opposite.size_d I.level hs hy).symm
  · exact (I.opposite.size_nu I.level hs hy).symm
  · exact (I.opposite.size_eta I.level hs hy).symm

end Lengths

section Point

variable {q : ChartPoint} (hq : q ∈ Lapse.slab s)
include hq

/-- The null lapse of U at every angle. -/
theorem wave_b (θ : Sphere) : I.wave.b q θ = I.P.b (I.U I.σ) q θ := increasing_b (I.phase I.σ) θ hq

/-- The normal V of U at every angle. -/
theorem wave_N (θ : Sphere) : I.wave.N q θ = (0,I.P.V (I.U I.σ) q θ) :=
  increasing_N (I.phase I.σ) θ hq

/-- `W = d_ωV[v]`, a vector of the slice. -/
theorem W_eq : I.W q = (0,angularD (fun θ => I.P.V (I.U I.σ) q θ) I.θ I.v) := by
  have hN : (fun θ => I.wave.N q θ) =
      fun θ => ContinuousLinearMap.inr ℝ ℝ ChartSpace (I.P.V (I.U I.σ) q θ) :=
    funext fun θ => I.wave_N hq θ
  have hV : (fun θ => I.P.V (I.U I.σ) q θ) = fun θ => PhaseSlab.normal I.wave q θ :=
    funext fun θ => (congrArg Prod.snd (I.wave_N hq θ)).symm
  rw [W,PositivePhase.W,turn,AngularGeometry.angular_direction]
  refine (congrArg (fun f => angularD f I.θ I.v) hN).trans ?_
  refine PhaseSlab.angularD_clm (ContinuousLinearMap.inr ℝ ℝ ChartSpace) ?_ I.v
  exact (PhaseSlab.normal_smooth I.wave hq.1 (mem_univ I.θ)).congr_of_eventuallyEq
    (.of_forall fun θ => congrFun hV θ)

/-- `p = d_ωb[v]`. -/
theorem p_eq : I.p q = angularD (fun θ => I.P.b (I.U I.σ) q θ) I.θ I.v := by
  rw [p,PositivePhase.bdot,turn,AngularGeometry.angular_direction]
  exact congrArg (fun f => angularD f I.θ I.v) (funext fun θ => I.wave_b hq θ)

/-- `C` is the restriction of `d_ωχ[v]` to the tangent plane of the cut. -/
theorem C_apply (Y Y' : ChartPoint) : I.C q Y Y' =
    I.chiTurn q (I.wave.proj q I.θ Y) (I.wave.proj q I.θ Y') :=
  PhaseFields.dchi_restrict I.wave I.turn hq Y Y'

/-- `Z` is the restriction of `d_ωζ[v]` to the tangent plane of the cut. -/
theorem Z_apply (Y : ChartPoint) : I.Z q Y = I.zetaTurn q (I.wave.proj q I.θ Y) :=
  PhaseFields.dzeta_restrict I.wave I.turn hq Y

variable {f : Index → ChartPoint} (hf : I.wave.ScreenPair q I.θ f)
include hf

/-- `|DW|²` with an arbitrary orthonormal screen basis. -/
theorem DW_sq : I.length .DW q ^ 2 =
    vsize I.slab.product q (I.DW q (I.wave.L q I.θ)) ^ 2 +
      vsize I.slab.product q (I.DW q (I.wave.B q I.θ)) ^ 2 +
        ∑ i, vsize I.slab.product q (I.DW q (f i)) ^ 2 := turnSize_sq hq.1 (mem_univ I.θ) hf _

/-- In `|DW|_obs` the first two terms enter with half their sum. -/
theorem observer_sq : I.length .observer q ^ 2 =
    (vsize I.slab.product q (I.DW q (I.wave.L q I.θ)) ^ 2 +
      vsize I.slab.product q (I.DW q (I.wave.B q I.θ)) ^ 2) / 2 +
        ∑ i, vsize I.slab.product q (I.DW q (f i)) ^ 2 :=
  turnObserver_sq hq.1 (mem_univ I.θ) hf _

omit hf in
/-- `|DW|_obs ≤ |DW|`. -/
theorem observer_le : I.length .observer q ≤ I.length .DW q :=
  turnObserver_le hq.1 (mem_univ I.θ) _

end Point

end Curvature.Optical.FixedFace.FaceDirection
