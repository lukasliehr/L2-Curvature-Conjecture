import Curvature.FIO.Face.NullSlab
import Curvature.Optical.AngularGeometry.OpticalCutConnection
import Curvature.Optical.Buffer.Angular.TraceSplit
import Curvature.Optical.PhaseSlab.SecondForm
import Curvature.Optical.PhaseSlab.SliceConnection
import Curvature.Optical.Transported.Along

/-!
# Connections on an optical face

Lemma `st:fd140-1:chart`, the connections and the interior data. The section connection is the
projection `∇^P` in tangent directions. The pull-back `Ψ^*∇^P` is defined by differentiation along
the chart on the closed strip. The chain rule and `dΨ(∂_t) = nL` give
`D_t^scr(Ψ^*F) = Ψ^*(n∇^P_L F)` for covariant screen tensors and for screen vectors, including the
caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Chart (slotAction)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab)
open Slab (side)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Slab
variable {J : Time.Domain} (D : NormalSlab J Space Space) {p : ℝ × Space} {r : ℕ}

/-- The Christoffel form of `𝐃` in the Cartesian coordinates of the slab. -/
def conn : ℝ × Space → Chart.Lin (ℝ × Space) (Chart.Lin (ℝ × Space) (ℝ × Space)) :=
  D.ΓIn (chartAt Space (0 : Space))

theorem cov_conn (Y : ℝ × Space → ℝ × Space) (X : ℝ × Space) : D.cov p Y X =
    fderivWithin ℝ Y (side J.carrier Space) p X + conn D p X (Y p) := by
  rw [cov,covIn,rep_space]
  rfl

theorem covT_conn (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (X : ℝ × Space) :
    D.covT p T X = fderivWithin ℝ T (side J.carrier Space) p X -
      slotAction (E := ℝ × Space) r (conn D p X) (T p) := by
  have h : repT (chartAt Space p.2) T = T := by
    funext z
    change AngularGeometry.pull (frame (chartAt Space p.2) (z.1,z.2)).inverse (T (z.1,z.2)) = T z
    rw [frame_space,ContinuousLinearMap.inverse_id]
    rfl
  change D.covTIn (chartAt Space p.2) (repT (chartAt Space p.2) T) p X = _
  rw [covTIn,h]
  rfl

end Slab

namespace OpticalFace

variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} (C : OpticalFace B θ) (z : ℝ) {w : ℝ × R₂}
    {r : ℕ}

/-- The closed strip `[0,S] × ℝ²`. -/
local notation "𝓡" => ShortNull.Strip 0 S

/-! ### The pull-back of the screen connection -/

/-- The derivative `(Ψ^*∇^P)_V F` of a covariant tensor along the chart of the level. The tensor is
projected, differentiated with the pull-back of `𝐃` within the closed strip and projected. -/
def alongT (F : ℝ × R₂ → (ℝ × Space) [×r]→L[ℝ] ℝ) (w V : ℝ × R₂) : (ℝ × Space) [×r]→L[ℝ] ℝ :=
  pull (B.phase.proj (C.chart z w) θ)
    (fderivWithin ℝ (fun y => pull (B.phase.proj (C.chart z y) θ) (F y)) 𝓡 w V -
      slotAction (E := ℝ × Space) r (conn B.slab (C.chart z w) (fderivWithin ℝ (C.chart z) 𝓡 w V))
        (pull (B.phase.proj (C.chart z w) θ) (F w)))

/-- The derivative `(Ψ^*∇^P)_V Y` of a screen vector field along the chart of the level. -/
def alongV (Y : ℝ × R₂ → ℝ × Space) (w V : ℝ × R₂) : ℝ × Space :=
  B.phase.proj (C.chart z w) θ (Transported.Along.cov 𝓡 (C.chart z) (conn B.slab) V Y w)

/-- The derivative `D_t^scr` of covariant screen tensors in the transported time coordinate. -/
def screenTime (F : ℝ × R₂ → (ℝ × Space) [×r]→L[ℝ] ℝ) (w : ℝ × R₂) : (ℝ × Space) [×r]→L[ℝ] ℝ :=
  C.alongT z F w (1,0)

/-- The derivative `D_t^scr` of screen vectors in the transported time coordinate. -/
def screenTimeV (Y : ℝ × R₂ → ℝ × Space) (w : ℝ × R₂) : ℝ × Space := C.alongV z Y w (1,0)

variable {F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} {Y : ℝ × Space → ℝ × Space}

/-- The chain rule for the chart of the level on the closed slab. -/
theorem chart_chain {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × Space → G}
    (hf : ContDiffOn ℝ ∞ f (side (Icc 0 S) Space)) (hw : w ∈ 𝓡) (V : ℝ × R₂) :
    fderivWithin ℝ (fun y => f (C.chart z y)) 𝓡 w V =
      fderivWithin ℝ f (side (Icc 0 S) Space) (C.chart z w) (fderivWithin ℝ (C.chart z) 𝓡 w V) := by
  have h₁ := (hf.differentiableOn (by simp) (C.chart z w) ⟨hw.1,mem_univ _⟩).hasFDerivWithinAt
  have h₂ := ((C.chart_smooth z).differentiableOn (by simp) w hw).hasFDerivWithinAt
  have h := h₁.comp w h₂ fun q hq => ⟨hq.1,mem_univ _⟩
  exact DFunLike.congr_fun (h.fderivWithin (ClosedData.unique B.pos w hw)) V

/-- `(Ψ^*∇^P)_V(Ψ^*F) = Ψ^*(∇^P_{dΨ(V)}F)` for covariant tensors. -/
theorem alongT_pull (hF : B.phase.ScreenTensor θ F) (hw : w ∈ 𝓡) (V : ℝ × R₂) :
    C.alongT z (fun y => F (C.chart z y)) w V =
      B.phase.DP θ F (C.chart z w) (fderivWithin ℝ (C.chart z) 𝓡 w V) := by
  have hP : ContDiffOn ℝ ∞ (fun q => pull (B.phase.proj q θ) (F q)) (side (Icc 0 S) Space) :=
    (Buffer.tensor_contDiff hF.smooth).congr fun q hq => hF.screen q hq.1
  rw [alongT,PositivePhase.DP,covT_conn,C.chart_chain z hP hw]
  rfl

/-- `(Ψ^*∇^P)_V(Ψ^*Y) = Ψ^*(∇^P_{dΨ(V)}Y)` for vector fields. -/
theorem alongV_pull (hY : SmoothVector (Time.Domain.closedInterval B.pos) Y) (hw : w ∈ 𝓡)
    (V : ℝ × R₂) : C.alongV z (fun y => Y (C.chart z y)) w V =
      B.phase.DV θ Y (C.chart z w) (fderivWithin ℝ (C.chart z) 𝓡 w V) := by
  rw [alongV,Transported.Along.cov,PositivePhase.DV,cov_conn,
    C.chart_chain z (Buffer.vector_contDiff hY) hw]
  rfl

/-- The time derivative of the chart is `nL`. -/
theorem chart_time (hw : w ∈ 𝓡) : fderivWithin ℝ (C.chart z) 𝓡 w (1,0) =
    B.slab.n (C.chart z w) • B.phase.L (C.chart z w) θ := by
  have h := C.chart_deriv z hw 1 0
  have h0 : Parabolic.spatialDeriv C.x (w.1,(z,w.2)) (0,(0:R₂)) = 0 := map_zero _
  rw [h0,one_smul] at h
  exact h.trans (add_zero _)

/-- `D_t^scr(Ψ^*F) = Ψ^*(n∇^P_L F)` for covariant screen tensors, on the closed strip. -/
theorem screenTime_pull (hF : B.phase.ScreenTensor θ F) (hw : w ∈ 𝓡) :
    C.screenTime z (fun y => F (C.chart z y)) w = B.slab.n (C.chart z w) •
      B.phase.DP θ F (C.chart z w) (B.phase.L (C.chart z w) θ) := by
  rw [screenTime,C.alongT_pull z hF hw,C.chart_time z hw,PositivePhase.DP,PositivePhase.DP,
    map_smul]
  rfl

/-- `D_t^scr(Ψ^*Y) = Ψ^*(n∇^P_L Y)` for screen vectors, on the closed strip. -/
theorem screenTimeV_pull (hY : SmoothVector (Time.Domain.closedInterval B.pos) Y) (hw : w ∈ 𝓡) :
    C.screenTimeV z (fun y => Y (C.chart z y)) w = B.slab.n (C.chart z w) •
      B.phase.DV θ Y (C.chart z w) (B.phase.L (C.chart z w) θ) := by
  rw [screenTimeV,C.alongV_pull z hY hw,C.chart_time z hw,PositivePhase.DV,PositivePhase.DV,
    map_smul,map_smul]

end OpticalFace

/-! ### The section, the slices and the interior -/

section Structure
variable {S K t : ℝ} (B : BufferSlab S K) (θ : Sphere)

/-- The Levi-Civita connection of the metric induced on `P_t` is `∇_P`, the projection of `𝐃` in
tangent directions. This includes the caps. -/
theorem section_connection (ht : t ∈ Icc 0 S) (z : ℝ) :
    ∃ h : IsEmbeddedSlice (V := Space) ℝ CutLevel.Plane (B.phase.cut t θ z),
      letI := h.charted
      letI := h.manifold
      let ι : B.phase.cut t θ z → Space := Subtype.val
      ∃ hg : IsRiemannian 𝓘(ℝ,CutLevel.Plane)
          (inducedField 𝓘(ℝ,CutLevel.Plane) 𝓘(ℝ,Space) ι (B.slab.h t)),
        ∀ (q : B.phase.cut t θ z) (Y : ∀ q : B.phase.cut t θ z, TangentSpace 𝓘(ℝ,CutLevel.Plane) q),
          MDifferentiableAt 𝓘(ℝ,CutLevel.Plane) (𝓘(ℝ,CutLevel.Plane)).tangent (T% Y) q →
          ∀ Z : ℝ × Space → ℝ × Space, DifferentiableWithinAt ℝ Z (side (Icc 0 S) Space) (t,ι q) →
            (∀ᶠ q' in 𝓝 q, Z (t,ι q') =
              (0,mfderiv 𝓘(ℝ,CutLevel.Plane) 𝓘(ℝ,Space) ι q' (Y q'))) →
            ∀ u : TangentSpace 𝓘(ℝ,CutLevel.Plane) q,
              B.phase.DV θ Z (t,ι q) (0,mfderiv 𝓘(ℝ,CutLevel.Plane) 𝓘(ℝ,Space) ι q u) =
                (0,mfderiv 𝓘(ℝ,CutLevel.Plane) 𝓘(ℝ,Space) ι q
                  (hg.toSmoothMetric.vectorDerivative Y q u)) := by
  obtain ⟨h,hg,hc⟩ := B.phase.optical_cut_connection ht (mem_univ θ) z
  refine ⟨h,hg,fun q Y hY Z hZ he u => hc q Y hY Z ?_ he u⟩
  rw [rep_space]
  exact hZ

variable {B} in
/-- For spatial fields the spatial projection of `𝐃_X Y` is `∇_X Y`, with the Levi-Civita connection
of `g_t`, on the closed slab. -/
theorem spatial_connection {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) {Y : ℝ × Space → Space}
    (hY : SmoothVector (Time.Domain.closedInterval B.pos) fun q => ((0:ℝ),Y q)) (X : Space) :
    B.slab.cov p (fun q => ((0:ℝ),Y q)) (0,X) +
      B.slab.metric p (B.slab.cov p (fun q => ((0:ℝ),Y q)) (0,X)) (B.slab.T p) • B.slab.T p =
        ((0:ℝ),PhaseSlab.nabla B.slab hp (fun x => Y (p.1,x)) p.2 X) := by
  rw [← PhaseSlab.covE_slice B.slab hp hY X]
  exact (PhaseSlab.covE_projection B.slab hp Y (0,X)).symm

/-- On `(0,S) × ℝ³` the function `U = -u` is a datum of `st:fm098-1:normal-optical-data`. -/
def signedDatum : Negative B.slab.ambient univ :=
  PhaseSlab.signed B.phase (mem_univ θ) B.vacuum B.maximal

/-- The signed datum has `U = -u`, the function u is a datum of `st:geometry:optical-def`, and the
fields `b,N,L,B` of both conventions agree. The open slab is `(0,S) × ℝ³`. -/
theorem signedDatum_data (q : times (Time.Domain.closedInterval B.pos) × Space) :
    (slabPoint q).1 ∈ Ioo 0 S ∧ (signedDatum B θ).U q = -B.phase.phase θ (slabPoint q) ∧
    (signedDatum B θ).phase.u q = B.phase.phase θ (slabPoint q) ∧
    (signedDatum B θ).b q = B.phase.b (slabPoint q) θ ∧
    (signedDatum B θ).V q = B.phase.N (slabPoint q) θ ∧
    (signedDatum B θ).L q = B.phase.L (slabPoint q) θ ∧
    (signedDatum B θ).B q = B.phase.B (slabPoint q) θ := by
  refine ⟨?_,rfl,neg_neg _,PhaseSlab.signed_b B.phase _ B.vacuum B.maximal q,
    PhaseSlab.signed_V B.phase _ B.vacuum B.maximal q,
    PhaseSlab.signed_L B.phase _ B.vacuum B.maximal q,
    PhaseSlab.signed_B B.phase _ B.vacuum B.maximal q⟩
  rw [← interior_Icc]
  exact slabPoint_interior q

end Structure
end Curvature.FIO.Face
