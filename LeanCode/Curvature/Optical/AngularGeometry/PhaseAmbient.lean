import Curvature.Geometry.OpticalBasic.Null
import Curvature.Optical.AngularGeometry.Points
import Curvature.Optical.AngularGeometry.SlabAmbient

/-!
# The phase is a positive optical function on the open time interior

For `st:fm114-1:geometry`. At each angle the null equation and `du ≠ 0` follow from
`Tu = |∇u| > 0`. The null lapse, the normals, the projection and the coefficients `κ`, `d`, `θ`
and `χ` are those of the optical function on the normal product `I° × Σ`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab
open scoped NormalFoliation

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {p : ℝ × M} {θ : A}

local notation "𝓐" => 𝓘(ℝ,ℝ × E)

/-- The phase at a fixed angle is smooth on the slab. -/
theorem smooth_phase (hθ : θ ∈ O) : SmoothFunction J E (P.phase θ) := fun χ hχ => by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  refine (P.at_angle hχ hψ (preferred_angle hθ) (P.smooth_uIn hχ hψ)).congr fun z _ => ?_
  simp only [uIn,coord,phase,(chartAt G θ).left_inv (mem_chart_source G θ)]

variable {P} in
/-- The null vector is the metric dual of `-b du`. -/
theorem L_lower (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    D.metric p (P.L p θ) X = -(P.b p θ * diff J (P.phase θ) p X) := by
  have h := LocalOptics.L_lower (mem_point (P := P) hp hθ) X
  rw [metric_at (P := P) hp hθ,L_at hp hθ,b_at hp hθ]
  refine h.trans (congrArg (fun a : Lin (ℝ × E) ℝ => -(_ * a X)) ?_)
  exact P.D_uIn (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p)
    (preferred_angle hθ)

variable {P} in
theorem phase_diff (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    diff J (P.phase θ) p X = -(P.b p θ)⁻¹ * D.metric p (P.L p θ) X := by
  rw [L_lower hp hθ]
  have h := (P.b_pos hp hθ).ne'
  field_simp

variable {P} in
theorem phase_rate (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    diff J (P.phase θ) p (D.T p) = (P.b p θ)⁻¹ := by
  have h := (P.laws hp hθ).LT
  rw [phase_diff hp hθ,show D.metric p (P.L p θ) (D.T p) = -1 from h]
  ring

private theorem open_gradient (hθ : θ ∈ O) (q : times J × M) :
    gradient 𝓐 D.ambient.metric (fun q : times J × M => P.phase θ (slabPoint q)) q =
      -(P.b (slabPoint q) θ)⁻¹ • P.L (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  apply D.ambient.metric_injective q
  refine ContinuousLinearMap.ext fun X => ?_
  rw [D.ambient.smooth.gradient_pairing,open_diff (P.smooth_phase hθ),phase_diff hp hθ]
  refine Eq.trans ?_ (D.ambient_metric q _ X).symm
  rw [map_smul]
  rfl

/-- At a fixed angle the phase is a positive optical function on the open time interior. -/
def onOpen (hθ : θ ∈ O) : Optical.Phase D.ambient (univ : Set (times J × M)) where
  dimension := by
    rw [finrank_prod,finrank_self,D.dimension]
    norm_num
  isOpen := isOpen_univ
  u := fun q => P.phase θ (slabPoint q)
  smooth := (open_smooth (P.smooth_phase hθ)).contMDiffOn
  null := fun q _ => by
    have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
    rw [P.open_gradient hθ,D.ambient_metric q,map_smul,map_smul,smul_apply]
    have h := (P.laws hp hθ).LL
    rw [show D.metric (slabPoint q) (P.L (slabPoint q) θ) (P.L (slabPoint q) θ) = 0 from h]
    simp
  regular := fun q _ h => by
    have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
    have h₁ := (open_diff (P.smooth_phase hθ) q (D.T (slabPoint q))).symm.trans
      (DFunLike.congr_fun h _)
    rw [phase_rate hp hθ] at h₁
    exact (inv_pos.mpr (P.b_pos hp hθ)).ne' h₁
  positive := fun q _ => by
    have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
    have h : Curvature.act D.ambient.T (fun q : times J × M => P.phase θ (slabPoint q)) q =
        (P.b (slabPoint q) θ)⁻¹ :=
      (congrArg (mvfderiv 𝓐 _ q) (D.ambient_T q)).trans
        ((open_diff (P.smooth_phase hθ) q _).trans (phase_rate hp hθ))
    exact h ▸ inv_pos.mpr (P.b_pos hp hθ)

variable (hθ : θ ∈ O) (q : times J × M)

theorem onOpen_b : (P.onOpen hθ).b q = P.b (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  have h : Curvature.act D.ambient.T (fun q : times J × M => P.phase θ (slabPoint q)) q =
      (P.b (slabPoint q) θ)⁻¹ :=
    (congrArg (mvfderiv 𝓐 _ q) (D.ambient_T q)).trans
      ((open_diff (P.smooth_phase hθ) q _).trans (phase_rate hp hθ))
  exact (congrArg Inv.inv h).trans (inv_inv _)

theorem onOpen_L : (P.onOpen hθ).L q = P.L (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  have hb := (P.b_pos hp hθ).ne'
  rw [(P.onOpen hθ).generator (mem_univ q),P.onOpen_b hθ q]
  refine (congrArg (-P.b (slabPoint q) θ • ·) (P.open_gradient hθ q)).trans ?_
  change -P.b (slabPoint q) θ • (-(P.b (slabPoint q) θ)⁻¹ • P.L (slabPoint q) θ) = _
  rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hb,one_smul]

theorem onOpen_N : (P.onOpen hθ).N q = P.N (slabPoint q) θ := by
  have h : D.ambient.T q + (P.onOpen hθ).N q = P.L (slabPoint q) θ := P.onOpen_L hθ q
  rw [D.ambient_T q] at h
  exact add_left_cancel h

theorem onOpen_Lbar : (P.onOpen hθ).Lbar q = P.B (slabPoint q) θ :=
  congrArg₂ (fun a b : ℝ × E => a - b) (D.ambient_T q) (P.onOpen_N hθ q)

/-- The screen projections agree. -/
theorem onOpen_proj (X : ℝ × E) :
    ((P.onOpen hθ).screen.fibre q).proj X = P.proj (slabPoint q) θ X := by
  have h := ((P.onOpen hθ).screen.validAt (mem_univ q)).proj_formula X
  have hT := D.ambient_T q
  have hN := P.onOpen_N hθ q
  have h₁ : D.ambient.metric q X (D.ambient.T q) =
      D.metric (slabPoint q) X (D.T (slabPoint q)) :=
    (D.ambient_metric q _ _).trans (congrArg (D.metric (slabPoint q) X) hT)
  have h₂ : D.ambient.metric q X ((P.onOpen hθ).N q) =
      D.metric (slabPoint q) X (P.N (slabPoint q) θ) :=
    (D.ambient_metric q _ _).trans (congrArg (D.metric (slabPoint q) X) hN)
  exact h.trans (congrArg₂ (fun a b : ℝ × E => X + a - b)
    (congrArg₂ (fun (c : ℝ) (v : ℝ × E) => c • v) h₁ hT)
    (congrArg₂ (fun (c : ℝ) (v : ℝ × E) => c • v) h₂ hN))

variable {P} in
/-- A projected vector is tangent to the slice. -/
theorem proj_horizontal (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (X : ℝ × E) :
    (P.proj p θ X).1 = 0 := by
  have h : D.metric p (D.T p) (P.proj p θ X) = 0 := (P.laws hp hθ).T_pair X
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have h₁ : D.metric p (D.T p) (P.proj p θ X) =
      -(D.n p)^2 * (D.n p)⁻¹ * (P.proj p θ X).1 + D.slice p (0:E) (P.proj p θ X).2 :=
    D.metric_apply p _ _
  rw [h,map_zero,zero_apply,add_zero] at h₁
  have h₂ : -(D.n p)^2 * (D.n p)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hn)) (inv_ne_zero hn)
  exact (mul_eq_zero.mp h₁.symm).resolve_left h₂

/-- The covector `κ = k(N,·)` of the optical function, on projected vectors. -/
theorem onOpen_kappa (X : ℝ × E) :
    (P.onOpen hθ).kappa q (P.proj (slabPoint q) θ X).2 = (P.jet (slabPoint q) θ).kappa X := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  change D.ambient.second q.1 q.2 ((P.onOpen hθ).N q : ℝ × E).2 _ = _
  rw [D.ambient_second,P.onOpen_N hθ q]
  refine (P.jet_k (θ := θ) _ _).symm.trans ?_
  rw [Jet.kappa_apply]
  exact congrArg ((P.jet (slabPoint q) θ).k (P.N (slabPoint q) θ))
    (Prod.ext (proj_horizontal hp hθ X).symm rfl)

/-- The damping `d = k(N,N) - N(log n)` of the optical function. -/
theorem onOpen_d : (P.onOpen hθ).d q = (P.jet (slabPoint q) θ).d := by
  have h₁ : (P.onOpen hθ).kappa q ((P.onOpen hθ).N q : ℝ × E).2 =
      (P.jet (slabPoint q) θ).delta := by
    change D.ambient.second q.1 q.2 ((P.onOpen hθ).N q : ℝ × E).2 _ = _
    rw [D.ambient_second,P.onOpen_N hθ q]
    exact (P.jet_k (θ := θ) _ _).symm
  have h₂ : Curvature.act (P.onOpen hθ).N (Real.log ∘ D.ambient.lapseValue) q =
      (P.jet (slabPoint q) θ).qn :=
    (congrArg (mvfderiv 𝓐 _ q) (P.onOpen_N hθ q)).trans (open_diff P.smooth_logn q _)
  exact congrArg₂ (fun a b : ℝ => a - b) h₁ h₂

/-- The null second form of the optical function. -/
theorem onOpen_chi (X Y : ℝ × E) :
    letI := tangent_finite 𝓐 q
    bilinear ((P.onOpen hθ).chi q) X Y = (P.jet (slabPoint q) θ).chi X Y := by
  letI := tangent_finite 𝓐 q
  have h := (P.onOpen hθ).screen.second_apply (P.onOpen hθ).L q X Y
  refine h.trans ?_
  rw [P.onOpen_proj hθ q X,P.onOpen_proj hθ q Y]
  have hL := D.ambient_derivative (Y' := fun q => P.L q θ) (P.onOpen_L hθ)
    (((P.onOpen hθ).smooth_L.contMDiffAt (isOpen_univ.mem_nhds (mem_univ q))).mdifferentiableAt
      (by simp)) (P.proj (slabPoint q) θ X)
  exact (congrArg (fun v => D.ambient.metric q v (P.proj (slabPoint q) θ Y)) hL).trans
    (D.ambient_metric q _ _)

end Curvature.Optical.AngularGeometry.PositivePhase
