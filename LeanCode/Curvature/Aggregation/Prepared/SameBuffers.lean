import Curvature.Aggregation.Prepared.SameMeasures
import Curvature.Optical.Buffer.Angular.OrdinaryLengths
import Curvature.Optical.Buffer.Prepared
import Curvature.Optical.PhaseSlab.CutWeights

/-!
# Charts, alignment and frames on slabs with the same values

For `st:angular:sectors`. The normalized optical chart, the alignment of the normals with an
isometry and the norms on own faces and sections depend only on the lapse, the slice metrics and the
phase at the times of the closed slab. An orthonormal frame of the slices is one for every slab with
the same metric, with the same connection coefficients there.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Buffer

open AngularGeometry AngularGeometry.NormalSlab
open Angular (ChartPlane Space Sphere planeAt)
open Dispersive (angularD)
open NormalData (Ψ)
open PhaseSlab (OpticalSlab)

variable {J : Time.Domain} {D D' D'' : NormalSlab J Space Space}

theorem SameSlab.trans (h : SameSlab D D') (h' : SameSlab D' D'') : SameSlab D D'' :=
  ⟨fun p hp => (h.lapse p hp).trans (h'.lapse p hp),
    fun t ht => (h.slices t ht).trans (h'.slices t ht)⟩

theorem SameSlab.mapNorm (h : SameSlab D D') {p : ℝ × Space} (hp : p.1 ∈ J.carrier) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : F →L[ℝ] Space) :
    mapNorm D p T = mapNorm D' p T := by
  simp only [Buffer.mapNorm,h.length hp]

/-! ### Frames -/

section Frame

variable (F : SliceFrame D) (h : SameSlab D D')

/-- The same frame on a slab with the same metric. -/
def SliceFrame.transfer : SliceFrame D' where
  E := F.E
  smooth := F.smooth
  ortho p hp i j := by
    rw [← h.slice hp]
    exact F.ortho p hp i j

theorem SliceFrame.transfer_vec {q : ℝ × Space} (hq : q.1 ∈ J.carrier) (β : Fin 4) :
    (F.transfer h).vec β q = F.vec β q :=
  Fin.cases (motive := fun β => (F.transfer h).vec β q = F.vec β q) (h.T hq).symm (fun _ => rfl) β

/-- The connection coefficients of the frame agree at the times of the slab. -/
theorem SliceFrame.transfer_conn {q : ℝ × Space} (hq : q.1 ∈ J.carrier) (μ β γ : Fin 4) :
    (F.transfer h).conn μ β γ q = F.conn μ β γ q := by
  rw [SliceFrame.conn,SliceFrame.conn,F.transfer_vec h hq,F.transfer_vec h hq,h.metric hq,
    h.cov hq fun q hq => (F.transfer_vec h hq β).symm]

/-- The four slice norms of the connection agree, so the smallness of a frame is kept. -/
theorem SliceFrame.transfer_small {η : ℝ} (hF : F.Small η) : (F.transfer h).Small η := by
  have h₁ (q : ℝ × Space) (hq : q.1 ∈ J.carrier) :
      SliceFrame.size (F.transfer h).upper q = SliceFrame.size F.upper q :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ =>
      congrArg (· ^ 2) (F.transfer_conn h hq _ _ _))
  have h₂ (q : ℝ × Space) (hq : q.1 ∈ J.carrier) :
      SliceFrame.size (F.transfer h).upper₀ q = SliceFrame.size F.upper₀ q :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ =>
      congrArg (· ^ 2) (F.transfer_conn h hq _ _ _))
  have hd (μ β γ : Fin 4) (q : ℝ × Space) (hq : q.1 ∈ J.carrier) (ν : Fin 4) :
      diff J ((F.transfer h).conn μ β γ) q ((F.transfer h).vec ν q) =
        diff J (F.conn μ β γ) q (F.vec ν q) := by
    rw [F.transfer_vec h hq,diff_same (fun q hq => F.transfer_conn h hq μ β γ) hq]
  have h₃ (q : ℝ × Space) (hq : q.1 ∈ J.carrier) :
      (F.transfer h).dframe (F.transfer h).upper q = F.dframe F.upper q :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (· ^ 2) (hd _ _ _ q hq _))
  have h₄ (q : ℝ × Space) (hq : q.1 ∈ J.carrier) :
      (F.transfer h).dspace (F.transfer h).upper₀ q = F.dspace F.upper₀ q :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (· ^ 2) (hd _ _ _ q hq _))
  have key {f g : ℝ × Space → ℝ} (r : ℝ≥0∞) (hf : ∀ q : ℝ × Space, q.1 ∈ J.carrier → f q = g q) :
      (⨆ t ∈ J.carrier, eLpNorm (fun x => f (t,x)) r (PhaseSlab.sliceVolume D' t)) ≤
        ⨆ t ∈ J.carrier, eLpNorm (fun x => g (t,x)) r (PhaseSlab.sliceVolume D t) := by
    refine iSup₂_mono fun t ht => ?_
    rw [h.sliceVolume t,show (fun x => f (t,x)) = fun x => g (t,x) from
      funext fun x => hf (t,x) ht]
  exact ⟨(add_le_add (key 2 h₁) (key 2 h₃)).trans hF.spatial,
    (add_le_add (key 4 h₂) (key 2 h₄)).trans hF.temporal⟩

end Frame

namespace SamePhase

variable {S Λ Λ' : ℝ}

/-! ### Norms on faces and sections -/

section Norms

variable {Q Q' : OpticalSlab S Space} (H : SamePhase Q.phase Q'.phase) (r : ℝ≥0∞) (θ : Sphere)
    {F G : ℝ × Space → ℝ≥0∞} (hF : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → F q = G q)
include H hF

/-- The suprema of the norms on the own faces agree. -/
theorem ownNorm : Q.ownNorm r θ F = Q'.ownNorm r θ G := by
  refine iSup_congr fun v => ?_
  rw [← H.face v θ]
  refine eLpNorm_congr_ae ?_
  filter_upwards [OpticalSlab.face_mem (Q := Q) v θ] with q hq using hF q hq.1

/-- The suprema of the norms on the sections agree. -/
theorem secNorm : Q.secNorm r θ F = Q'.secNorm r θ G := by
  refine iSup_congr fun t => iSup_congr fun ht => iSup_congr fun v => ?_
  rw [← H.sectionArea t v θ,show (fun x => F (t,x)) = fun x => G (t,x) from
    funext fun x => hF (t,x) ht]

end Norms

/-! ### Charts and alignment -/

variable {B : BufferSlab S Λ} {B' : BufferSlab S Λ'} (H : SamePhase B.phase B'.phase)
include H

/-- The optical maps `(u,d_ωu)` agree at the times of the slab. -/
theorem opticalMap {t : ℝ} (ht : t ∈ Icc 0 S) (θ : Sphere) : Ψ B.u t θ = Ψ B'.u t θ := by
  have h : NormalData.slice B.u t = NormalData.slice B'.u t :=
    funext fun z => H.phase t ht z.1 z.2
  exact congrArg (fun a : Space × Sphere → ℝ => phaseMap a θ) h

/-- The null lapse, the normal, their angular derivatives and the Gram form agree. -/
theorem buffer_fields {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) : B.b q = B'.b q ∧ B.N q = B'.N q ∧
    B.db q = B'.db q ∧ B.dN q = B'.dN q ∧ B.G q = B'.G q := by
  have h₁ : B.b q = B'.b q := funext fun θ => H.b hq θ
  have h₂ : B.N q = B'.N q := funext fun θ => congrArg Prod.snd (H.N hq θ)
  have h₃ : B.db q = B'.db q := funext fun θ => congrArg (fun f : Sphere → ℝ => angularD f θ) h₁
  have h₄ : B.dN q = B'.dN q :=
    funext fun θ => congrArg (fun f : Sphere → Space => angularD f θ) h₂
  refine ⟨h₁,h₂,h₃,h₄,funext fun θ => ?_⟩
  rw [BufferSlab.G,BufferSlab.G,h₄,H.slab.slice hq]

/-- The chart `(-u,-d_ωu)` is normalized at `h` for both phases. -/
theorem normalized {h : ℝ} (N : B.Normalized h) : B'.Normalized h where
  diffeo t ht θ := H.opticalMap ht θ ▸ N.diffeo t ht θ
  forward t ht θ x v := by
    rw [← H.opticalMap ht θ,← H.slab.length (p := (t,x)) ht]
    exact N.forward t ht θ x v
  inverse t ht θ x v := by
    rw [← H.opticalMap ht θ,← H.slab.length (p := (t,x)) ht]
    exact N.inverse t ht θ x v
  close t ht x θ := by
    obtain ⟨h₁,-,h₃,-,h₅⟩ := H.buffer_fields (q := (t,x)) ht
    rw [BufferSlab.gramDefect,← h₁,← h₃,← h₅]
    exact N.close t ht x θ
  chord t ht x θ ν := by
    rw [← (H.buffer_fields (q := (t,x)) ht).2.1,← H.slab.length (p := (t,x)) ht]
    exact N.chord t ht x θ ν

/-- The same isometries align the normals of both phases with the directions of `ℝ³`. -/
theorem aligned {ε I₀ : ℝ} (N : B.Aligned ε I₀) : B'.Aligned ε I₀ where
  nonneg := N.nonneg
  frame t ht x := by
    obtain ⟨Q,h₁,h₂⟩ := N.frame t ht x
    obtain ⟨-,h₃,-,h₄,-⟩ := H.buffer_fields (q := (t,x)) ht
    refine ⟨Q,fun v w => ?_,fun θ => ?_⟩
    · rw [← H.slab.slice (p := (t,x)) ht]
      exact h₁ v w
    · rw [← h₃,← h₄,← H.slab.length (p := (t,x)) ht,← H.slab.mapNorm (p := (t,x)) ht]
      exact h₂ θ
  seed x := by
    have h : (fun z : Space × Sphere => B'.u (0,z.1,z.2) - ⟪z.1,(z.2 : Space)⟫) =
        fun z => B.u (0,z.1,z.2) - ⟪z.1,(z.2 : Space)⟫ := funext fun z =>
      congrArg (· - ⟪z.1,(z.2 : Space)⟫) (H.phase 0 (left_mem_Icc.mpr B.pos.le) z.1 z.2).symm
    rw [h]
    exact N.seed x

end SamePhase
end Curvature.Optical.Buffer
