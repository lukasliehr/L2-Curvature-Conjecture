import Curvature.Optical.AngularGeometry.JetMap
import Curvature.Optical.AngularGeometry.Phase
import Curvature.Optical.AngularGeometry.SlabCov

/-!
# The optical coefficients on the slab

For `st:fm114-1:geometry`. The first order data of the phase at a point and an angle are the
metric, the unit normals and the first derivatives of `T`, `L`, `log n` and `log b` on the slab.
In every product chart and every chart of the angles they are the data of `LocalOptics`, by the
independence of the connection from the chart. The laws of an optical family follow at every
point, including the points of an included endpoint.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Atlas (differential)
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {χ : OpenPartialHomeomorph M E} {ψ : OpenPartialHomeomorph A G} {p : ℝ × M} {θ : A}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The logarithm of the lapse. -/
def logn (_ : PositivePhase D G O) (p : ℝ × M) : ℝ := Real.log (D.n p)

/-- The logarithm of the null lapse at a fixed angle. -/
def logb (θ : A) (p : ℝ × M) : ℝ := Real.log (P.b p θ)

/-- The first order data of the phase. The coefficients χ, η, θ, γ, κ, v, ζ, U, δ, q_n, d and ν
of the definition are the functions of these data in `Jet`. -/
def jet (p : ℝ × M) (θ : A) : Jet (ℝ × E) where
  g := D.metric p
  T := D.T p
  N := P.N p θ
  DT := D.cov p D.T
  DL := D.cov p (fun q => P.L q θ)
  dn := diff J P.logn p
  db := diff J (P.logb θ) p

theorem jet_L : (P.jet p θ).L = P.L p θ := rfl
theorem jet_B : (P.jet p θ).B = P.B p θ := rfl

/-- The second form of the data restricts to `k(X,Y) = -g(D_X T,Y)` on slice vectors. -/
theorem jet_k (X Y : E) : (P.jet p θ).k (0,X) (0,Y) = D.k p X Y := rfl

theorem frame_T (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) :
    frame χ p (D.T p) = D.TIn χ (coords χ p) := by
  rw [frame_apply hχ hx,TIn,D.lapseIn_coords hx]
  exact Prod.ext rfl (map_zero (differential hχ hx))

variable [IsManifold 𝓘(ℝ,E) ∞ M] (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
  (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
  (hθ : θ ∈ ψ.source ∩ O)
include hp hx hθ

theorem mem_optics : (coords χ p,ψ θ) ∈ (P.optics hχ hψ).R := P.mem_chart hp hx hθ

theorem b_chart : (P.optics hχ hψ).b (coords χ p,ψ θ) = P.b p θ := by
  have hd := (P.phase_differentiable hχ hψ hp hx hθ).differentiableWithinAt
  change ((NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ)
    (D.TIn χ (coords χ p)))⁻¹ = _
  rw [P.D_uIn hχ hψ hp hx hθ,D.rate_chart hp hx hd]
  rfl

theorem L_chart : (P.optics hχ hψ).L (coords χ p,ψ θ) = frame χ p (P.L p θ) := by
  have hd := (P.phase_differentiable hχ hψ hp hx hθ).differentiableWithinAt
  have hz := coords_mem (χ := χ) hp hx
  have hb := P.b_chart hχ hψ hp hx hθ
  have hn := (D.positive p.1 hp p.2).ne'
  have hr : P.b p θ * D.rate p (P.phase θ) = 1 :=
    inv_mul_cancel₀ (P.positive p hp θ hθ.2).ne'
  rw [LocalOptics.L,hb]
  change -(P.b p θ) • (D.metricIn χ (coords χ p)).inverse
    ((NormalSlab.patch J χ (P.open_angles ψ)).D (P.uIn χ ψ) (coords χ p,ψ θ)) = _
  rw [P.D_uIn hχ hψ hp hx hθ,D.inverse_metricIn hχ hz,D.rate_chart hp hx hd,
    D.lapseIn_coords hx,← D.grad_chart hχ hp hx hd,frame_apply hχ hx]
  refine Prod.ext ?_ ?_
  · change -(P.b p θ) * (-(D.n p)⁻¹ * D.rate p (P.phase θ)) = (D.n p)⁻¹ + 0
    linear_combination (D.n p)⁻¹ * hr
  · change -(P.b p θ) • differential hχ hx (D.grad p (P.phase θ)) =
      differential hχ hx (show E from 0 + -(P.b p θ • P.gradU p θ))
    rw [zero_add,neg_smul]
    exact ((map_neg (differential hχ hx) _).trans
      (congrArg Neg.neg (map_smul (differential hχ hx) _ _))).symm

theorem N_chart : (P.optics hχ hψ).N (coords χ p,ψ θ) = frame χ p (P.N p θ) := by
  have h : P.N p θ = P.L p θ - D.T p := (add_sub_cancel_left _ _).symm
  rw [h,map_sub,frame_T hχ hx,← P.L_chart hχ hψ hp hx hθ]
  rfl

omit hp hx in
/-- A smooth field in the charts restricts to a smooth field at one angle. -/
theorem at_angle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (ℝ × E) × G → F}
    (hf : (P.optics hχ hψ).Smooth f) :
    ContDiffOn ℝ ∞ (fun z => f (z,ψ θ)) (region J χ) :=
  ContDiffOn.comp hf (contDiffOn_id.prodMk contDiffOn_const) fun _ hz =>
    ⟨hz,ψ.map_source hθ.1,by rw [mem_preimage,ψ.left_inv hθ.1]; exact hθ.2⟩

end Curvature.Optical.AngularGeometry.PositivePhase

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {χ : OpenPartialHomeomorph M E} {ψ : OpenPartialHomeomorph A G} {p : ℝ × M} {θ : A}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem region_point {z : ℝ × E} (hz : z ∈ region J χ) :
    ∃ p : ℝ × M, p.1 ∈ J.carrier ∧ p.2 ∈ χ.source ∧ z = coords χ p :=
  ⟨(z.1,χ.symm z.2),hz.1.1,χ.map_target hz.2.2,Prod.ext rfl (χ.right_inv hz.2.2).symm⟩

namespace NormalSlab

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smooth_T (D : NormalSlab J E M) : SmoothVector J D.T := fun χ hχ => by
  have h : ContDiffOn ℝ ∞ (D.TIn χ) (region J χ) := fun z hz =>
    (((D.smooth_lapseIn ⟨hz.1.1,hz.2.2⟩ hχ).inv
      (D.lapseIn_pos ⟨hz.1.1,hz.2.2⟩).ne').prodMk contDiffWithinAt_const).mono inter_subset_left
  refine h.congr fun z hz => ?_
  obtain ⟨p,hp,hx,rfl⟩ := region_point hz
  rw [rep_coords hx,PositivePhase.frame_T hχ hx]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smooth_lapse (D : NormalSlab J E M) : SmoothFunction J E D.n := fun _ hχ _ hz =>
  (D.smooth_lapseIn ⟨hz.1.1,hz.2.2⟩ hχ).mono inter_subset_left

end NormalSlab

namespace PositivePhase

omit [NormedSpace ℝ G] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem preferred_angle (hθ : θ ∈ O) : θ ∈ (chartAt G θ).source ∩ O := ⟨mem_chart_source G θ,hθ⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem smooth_logn : SmoothFunction J E P.logn := fun χ hχ =>
  (D.smooth_lapse χ hχ).log fun _ hz => (D.lapseIn_pos ⟨hz.1.1,hz.2.2⟩).ne'

theorem smooth_L (hθ : θ ∈ O) : SmoothVector J (fun q => P.L q θ) := fun χ hχ => by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  refine (P.at_angle hχ hψ (preferred_angle hθ)
    (LocalOptics.smooth_L (P := P.optics hχ hψ))).congr fun z hz => ?_
  obtain ⟨p,hp,hx,rfl⟩ := region_point hz
  rw [rep_coords hx,P.L_chart hχ hψ hp hx (preferred_angle hθ)]

theorem smooth_logb (hθ : θ ∈ O) : SmoothFunction J E (P.logb θ) := fun χ hχ => by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  refine (P.at_angle hχ hψ (preferred_angle hθ)
    (LocalOptics.smooth_logb (P := P.optics hχ hψ))).congr fun z hz => ?_
  obtain ⟨p,hp,hx,rfl⟩ := region_point hz
  exact (coord_apply hx _).trans
    (congrArg Real.log (P.b_chart hχ hψ hp hx (preferred_angle hθ)).symm)

/-- The first order data on the slab are those of the optical family in every product chart. -/
theorem jet_chart (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hθ : θ ∈ ψ.source ∩ O) :
    Jet.Related (frame χ p) (P.jet p θ) ((P.optics hχ hψ).jet (coords χ p,ψ θ)) where
  g := fun X Y => (D.metricIn_frame hχ hx X Y).symm
  T := frame_T hχ hx
  N := (P.N_chart hχ hψ hp hx hθ).symm
  DT := fun X => by
    have hr : EqOn (rep χ D.T) (D.TIn χ) (region J χ) := fun z hz => by
      obtain ⟨q,hq,hy,rfl⟩ := region_point hz
      rw [rep_coords hy,frame_T hχ hy]
    change frame χ p (D.cov p D.T X) = _
    rw [D.cov_chart D.smooth_T hχ hp hx,covIn_congr D hr (mem_region.mpr ⟨hp,χ.map_source hx⟩)]
    rfl
  DL := fun X => by
    have hr : EqOn (rep χ fun q => P.L q θ) (fun z => (P.optics hχ hψ).L (z,ψ θ))
        (region J χ) := fun z hz => by
      obtain ⟨q,hq,hy,rfl⟩ := region_point hz
      exact (rep_coords hy _).trans (P.L_chart hχ hψ hq hy hθ).symm
    change frame χ p (D.cov p (fun q => P.L q θ) X) = _
    rw [D.cov_chart (P.smooth_L hθ.2) hχ hp hx,
      covIn_congr D hr (mem_region.mpr ⟨hp,χ.map_source hx⟩)]
    rfl
  dn := fun X => D.diff_chart P.smooth_logn hχ hp hx X
  db := fun X => by
    have hr : EqOn (coord χ (P.logb θ)) (fun z => (P.optics hχ hψ).logb (z,ψ θ))
        (region J χ) := fun z hz => by
      obtain ⟨q,hq,hy,rfl⟩ := region_point hz
      exact (coord_apply hy _).trans (congrArg Real.log (P.b_chart hχ hψ hq hy hθ).symm)
    have hz : coords χ p ∈ region J χ := mem_region.mpr ⟨hp,χ.map_source hx⟩
    change diff J (P.logb θ) p X = _
    rw [D.diff_chart (P.smooth_logb hθ.2) hχ hp hx,
      (region_near hr hz).fderivWithin_eq (hr hz)]
    rfl

/-- In the preferred charts the data agree without any transformation. -/
theorem jet_preferred (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : P.jet p θ =
    (P.optics (preferred_atlas p) (chart_mem_maximalAtlas θ)).jet
      (coords (preferred p) p,chartAt G θ θ) := by
  have h := P.jet_chart (preferred_atlas (E := E) p) (chart_mem_maximalAtlas θ) hp
    (preferred_source p) (preferred_angle hθ)
  have hf : frame (preferred p) p = .id ℝ (ℝ × E) :=
    ContinuousLinearMap.ext fun X => frame_preferred p X
  rw [hf] at h
  exact h.eq

/-- The unit relations and the symmetric Hessians of the time and of the phase, at every point
of the slab. -/
theorem laws (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : (P.jet p θ).Laws := by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  rw [P.jet_preferred hp hθ]
  exact LocalOptics.laws (P.mem_optics (preferred_atlas p) (chart_mem_maximalAtlas θ) hp
    (preferred_source p) (preferred_angle hθ))

end PositivePhase
end Curvature.Optical.AngularGeometry
