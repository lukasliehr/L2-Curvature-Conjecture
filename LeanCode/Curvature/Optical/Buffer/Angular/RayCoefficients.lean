import Curvature.Optical.Buffer.Angular.Reflect

/-!
# Ray coefficients in the optical chart

`st:fd093-1:sharp`. On every face of the prepared buffer the sizes of `χ`, `d`, `κ̄` and `ζ` have a
sum of `L^∞_yL²_t` norms at most `h ≤ K_bη`. The norm of each field is the supremum of its time
lengths over all labels. The four fields are those of the broad record on the level `-v` of the
signed phase, whose ray sum is bounded, and the labels are reflected.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry
open Cylinder (domain)
open Sharp (X)

namespace Face

variable {S Λ : ℝ} (f : Face) (B : BufferSlab S Λ)

/-- The sizes of `χ`, `d`, `κ̄` and `ζ` on the face. -/
def rayFields : Fin 4 → ℝ × Space → ℝ≥0∞ :=
  ![f.screenSize B fun q => two (f.chi B q),absSize (f.d B),
    f.screenSize B fun q => one (f.kappaBar B q),f.screenSize B fun q => one (f.zeta B q)]

end Face

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ) (e : planeAt F.face.θ) (he : ‖e‖ = 1)

/-- The sizes of screen tensors formed from the first order data of the phase. -/
theorem screenSize_eq {r : ℕ} {q : ℝ × Space} (hq : q.1 ∈ Icc 0 F.S)
    (T : Jet (ℝ × Space) → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    F.face.screenSize F.B (fun q => T (F.B.phase.jet q F.face.θ)) q =
      ENNReal.ofReal ((F.direction e he).wave.size q F.face.θ
        (T ((F.direction e he).wave.jet q F.face.θ))) := by
  rw [Face.screenSize,(F.same e he).size hq,(F.same e he).jet hq]
  rfl

/-- The absolute values of functions of the first order data of the phase. -/
theorem absSize_eq {q : ℝ × Space} (hq : q.1 ∈ Icc 0 F.S) (T : Jet (ℝ × Space) → ℝ) :
    Face.absSize (fun q => T (F.B.phase.jet q F.face.θ)) q =
      ENNReal.ofReal |T ((F.direction e he).wave.jet q F.face.θ)| := by
  rw [Face.absSize,(F.same e he).jet hq]
  rfl

/-- The places of `χ`, `d`, `κ̄` and `ζ` in the list of the signed face. -/
theorem rayFields_eq {t : ℝ} (ht : t ∈ Icc 0 F.S) (y : X) (i : Fin 4) :
    F.face.rayFields F.B i ((F.direction e he).point (t,y)) =
      ENNReal.ofReal ((F.direction e he).leaf.length
        ((F.direction e he).first (![0,4,3,1] i)) (t,y)) := by
  have hl := (F.direction e he).first_length (y := (t,y)) ⟨ht,mem_univ _⟩
  fin_cases i
  · exact (F.screenSize_eq e he ht fun j => two j.chi).trans
      (congrArg ENNReal.ofReal (hl 0).symm)
  · exact (F.absSize_eq e he ht fun j => j.d).trans (congrArg ENNReal.ofReal (hl 4).symm)
  · exact (F.screenSize_eq e he ht fun j => one j.U).trans
      (congrArg ENNReal.ofReal (hl 3).symm)
  · exact (F.screenSize_eq e he ht fun j => one j.zeta).trans
      (congrArg ENNReal.ofReal (hl 1).symm)

/-- The ray norms of the four fields on a face of the buffer. -/
theorem ray_coefficients :
    (Face.listNorm (F.face.normQ F.B) (F.face.rayFields F.B) ≤ ENNReal.ofReal F.h ∧
        F.h ≤ K*F.η) ∧
      (∀ i, F.face.normQ F.B (F.face.rayFields F.B i) =
        ⨆ y, timeSquare F.S (F.face.rayFields F.B i ∘ F.face.chart F.B) y) ∧
      ∀ i y, timeSquare F.S (F.face.rayFields F.B i ∘ F.face.chart F.B) y ≤
        ENNReal.ofReal (K*F.η) := by
  let e : planeAt F.face.θ := F.face.a 0
  have he : ‖e‖ = 1 := F.face.a.orthonormal.1 0
  have hn (i : Fin 4) := (F.norm_field e he ((F.direction e he).first_smooth _)
    (fun t ht y => F.rayFields_eq e he ht y i)).2
  have hs : Face.listNorm (F.face.normQ F.B) (F.face.rayFields F.B) =
      (F.direction e he).raySum := by
    rw [Face.listNorm,Fin.sum_univ_four,hn 0,hn 1,hn 2,hn 3]
    rfl
  have h₁ : Face.listNorm (F.face.normQ F.B) (F.face.rayFields F.B) ≤
      ENNReal.ofReal F.h := hs.trans_le (F.direction e he).raySum_le
  have h₂ (i : Fin 4) : F.face.normQ F.B (F.face.rayFields F.B i) =
      ⨆ y, timeSquare F.S (F.face.rayFields F.B i ∘ F.face.chart F.B) y := by
    rw [hn i,PlaneEnergy.Q]
    refine (Equiv.neg X).iSup_congr fun y => ?_
    rw [timeSquare_eq]
    refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)).trans
      (PlaneEnergy.extended_norm (fun t => (F.direction e he).leaf.length_nonneg _ (t,y)) 2)
    change F.face.rayFields F.B i (F.face.chart F.B (t,-y)) = _
    rw [F.chart_eq e he ht,neg_neg]
    exact F.rayFields_eq e he ht y i
  refine ⟨⟨h₁,F.ray⟩,h₂,fun i y => ?_⟩
  refine (le_iSup _ y).trans ((h₂ i).symm.le.trans (le_trans ?_ (h₁.trans
    (ENNReal.ofReal_le_ofReal F.ray))))
  exact Finset.single_le_sum
    (f := fun i => F.face.normQ F.B (F.face.rayFields F.B i))
    (fun _ _ => zero_le) (Finset.mem_univ i)

end SignedFace

/-- **Lemma** `st:fd093-1:sharp`, with `M_s = K_b`. -/
theorem AngularPrefix.ray_coefficients {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Initial.Annulus.Parameters A} {P : AngularChoices p}
    {S h η : ℝ} (D : AngularPrefix P S h η) (f : Face) :
    (Face.listNorm (f.normQ D.buffer.toBufferSlab) (f.rayFields D.buffer.toBufferSlab) ≤
        ENNReal.ofReal h ∧ h ≤ P.Kb*η) ∧
      (∀ i, f.normQ D.buffer.toBufferSlab (f.rayFields D.buffer.toBufferSlab i) =
        ⨆ y, timeSquare S (f.rayFields D.buffer.toBufferSlab i ∘ f.chart D.buffer.toBufferSlab) y) ∧
      ∀ i y, timeSquare S (f.rayFields D.buffer.toBufferSlab i ∘ f.chart D.buffer.toBufferSlab) y ≤
        ENNReal.ofReal (P.Kb*η) :=
  (D.signed f).ray_coefficients

end Curvature.Optical.Buffer
