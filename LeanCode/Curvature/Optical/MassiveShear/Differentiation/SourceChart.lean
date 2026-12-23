import Curvature.Optical.MassiveShear.Differentiation.Covariance
import Curvature.Optical.MassiveShear.Differentiation.Sheets

/-!
# The source in the charts of a cut

For `st:a19-massive-shear:differentiation`. In a framed chart of a cut the source `F_τ` has the
components `2^{-1/2}∂_{e_a}τ`. These are carried to each other by the change of charts, agree with
the components of `2^{-1/2}d_Pτ` in the parallel frame and with the array of the optical chart.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂)
open PhaseSlab (tau)
open Sharp (X)
open Slab (side)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

namespace Geometry

variable {S : ℝ} {G : Geometry S}

/-- `τ` is smooth on the slab at a fixed angle. -/
theorem Exterior.tau_contDiffOn (h : G.Exterior) (hc : G.Coordinates) (θ : Sphere) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => tau G.phase p θ) (ClosedData.cylinder 0 S Space) := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have hϑ : P.ψ θ ∈ P.W := P.subset (mem_of_mem_nhds hK)
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × Space => (p.1,p.2,P.ψ θ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  refine ((h.tauA P hc).smooth.comp h₂.contDiffOn fun p hp => ⟨hp.1,mem_univ _,hϑ⟩).congr
    fun p _ => ?_
  change _ = tau G.phase (p.1,p.2) (P.ang (P.ψ θ))
  rw [h₁]

end Geometry

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- The projected gradient along the chart is the derivative in the plane variable. -/
theorem gradP_lift {f : ℝ × Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ClosedData.cylinder 0 S Space)) (i : Fin 2) :
    G.phase.gradP θ f (C.Φ y) (C.E y i) = fderiv ℝ (fun y => f (C.Φ y)) y (C.L.e y i) := by
  have h₁ : G.phase.proj (C.Φ y) θ (C.E y i) = C.E y i := (C.screenPair y).fix C.time (mem_univ θ) i
  change (fderivWithin ℝ f (ClosedData.cylinder 0 S Space) (C.Φ y))
    (G.phase.proj (C.Φ y) θ (C.E y i)) = _
  rw [h₁]
  have h₂ := ((hf (C.Φ y) (C.mem y)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₃ : HasFDerivAt C.Φ (fderiv ℝ C.Φ y) y :=
    ((C.Φ_smooth.differentiable (by simp)) y).hasFDerivAt
  have h₄ := h₂.comp_hasFDerivAt y h₃ (.of_forall fun z => C.mem z)
  rw [show (fun y => f (C.Φ y)) = f ∘ C.Φ from rfl,h₄.fderiv]
  exact congrArg _ (C.tangent y _).symm

/-- The components of the source `F_τ` in a chart of a cut. -/
def source (y : X) : W₂ := WithLp.toLp 2 (0,WithLp.toLp 2 fun a =>
  (((√2)⁻¹ * fderiv ℝ (fun y => tau G.phase (C.Φ y) θ) y (C.L.e y a) : ℝ) : ℂ))

/-- The components of the source are carried by the change of charts. -/
theorem pull_source {C₁ C₂ : Sheet G t θ}
    (hf : ContDiffOn ℝ ∞ (fun p => tau G.phase p θ) (ClosedData.cylinder 0 S Space))
    (m : Passage C₁.L C₂.L) (hm : ∀ z, C₂.κ (m.map z) = C₁.κ z) :
    m.pull C₂.source = C₁.source := by
  funext x
  have hF := m.frameMatrix x
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · refine (hF.carry_tensor _ i j).trans ?_
    change _ = (0:ℂ)
    simp only [source,Submodule.coe_zero,PiLp.zero_apply,smul_zero,Finset.sum_const_zero]
  · refine (FrameMatrix.carry_covector (R := m.R x) _ i).trans ?_
    have h₁ : (fun y => tau G.phase (C₁.Φ y) θ) = (fun y => tau G.phase (C₂.Φ y) θ) ∘ m.map :=
      funext fun z => by
        change tau G.phase (t,C₁.κ z) θ = tau G.phase (t,C₂.κ (m.map z)) θ
        rw [hm]
    have h₂ : ContDiff ℝ ∞ fun y => tau G.phase (C₂.Φ y) θ :=
      contDiffOn_univ.mp (hf.comp C₂.Φ_smooth.contDiffOn fun y _ => C₂.mem y)
    have h₃ := fderiv_comp x ((h₂.differentiable (by simp)) (m.map x))
      ((m.smooth.differentiable (by simp)) x)
    have h₄ : fderiv ℝ (fun y => tau G.phase (C₁.Φ y) θ) x (C₁.L.e x i) =
        ∑ a, m.R x a i * fderiv ℝ (fun y => tau G.phase (C₂.Φ y) θ) (m.map x)
          (C₂.L.e (m.map x) a) := by
      rw [h₁,h₃,ContinuousLinearMap.comp_apply,m.frame x i,map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    change _ = (((√2)⁻¹ * fderiv ℝ (fun y => tau G.phase (C₁.Φ y) θ) x (C₁.L.e x i) : ℝ) : ℂ)
    rw [h₄,Finset.mul_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ((m.R x a i : ℝ) : ℂ) * (((√2)⁻¹ * _ : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (mul_left_comm _ _ _)

end Sheet

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (t : Time S)

/-- The source in the parallel frame of the face. -/
theorem source_sheet (θ : Sphere) (y : X) : D.source v θ (t.val,y) = (D.sheet v θ t).source y := by
  refine fibre_ext (fun i j => ?_) fun i => ?_
  · have h₁ : (D.face v θ).tensorPart 0 (t.val,y) = 0 := Subtype.ext (by
      change Massive.stfProject ℂ (WithLp.toLp 2 fun w =>
        (((D.face v θ).comp 0 (t.val,y) w : ℝ) : ℂ)) = 0
      have h₂ : (WithLp.toLp 2 fun w => (((D.face v θ).comp
          (0 : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) (t.val,y) w : ℝ) : ℂ)) =
            (0 : Hodge.Components ℂ 2) := PiLp.ext fun w => Complex.ofReal_zero
      rw [h₂,map_zero])
    exact congrArg (fun c : Massive.stf ℂ => c.val ![i,j]) h₁
  · refine ((D.face v θ).covectorPart_apply (V := fun p => AngularGeometry.one (D.sourceForm p θ))
      (z := (t.val,y)) i).trans ?_
    refine congrArg Complex.ofReal ?_
    rw [← D.sheet_E,← D.sheet_Φ]
    change (√2)⁻¹ * D.phase.gradP θ (fun q => tau D.phase q θ) ((D.sheet v θ t).Φ y)
      ((D.sheet v θ t).E y i) = _
    rw [(D.sheet v θ t).gradP_lift y (D.exterior.tau_contDiffOn D.coordinates θ) i]

variable (P : Patch) {ϑ : X} (hϑ : ϑ ∈ P.W)

/-- The source in the optical chart. -/
theorem source_optical (y : X) : D.labels P (D.sourceA P) (t.val,(v,y),ϑ) =
    (D.exterior.sheet P D.coordinates t.property v hϑ).source y :=
  (Geometry.optical_coefficients P D.exterior D.coordinates (Massive.block₂)).source t.val
    t.property v ϑ hϑ y

/-- The source of the parallel chart is carried from the optical chart. -/
theorem pull_optical_source : (D.passage v t P hϑ).pull
    (fun y => D.labels P (D.sourceA P) (t.val,(v,y),ϑ)) =
      fun y => D.source v (P.ang ϑ) (t.val,y) := by
  have h₁ := Sheet.pull_source (D.exterior.tau_contDiffOn D.coordinates (P.ang ϑ))
    (D.passage v t P hϑ) (C₁ := D.sheet v (P.ang ϑ) t)
    (C₂ := D.exterior.sheet P D.coordinates t.property v hϑ) (D.change_point v t P)
  rw [funext (D.source_optical v t P hϑ)]
  exact h₁.trans (funext fun y => (D.source_sheet v t (P.ang ϑ) y).symm)

end Prepared

end Curvature.Optical.MassiveShear
