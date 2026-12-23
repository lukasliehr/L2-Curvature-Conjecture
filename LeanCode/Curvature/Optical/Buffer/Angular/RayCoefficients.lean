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

namespace AngularPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
    (D : AngularPrefix P S h η) (f : Face)

section Fields

variable (e : planeAt f.θ) (he : ‖e‖ = 1)

/-- The sizes of screen tensors formed from the first order data of the phase. -/
theorem screenSize_eq {r : ℕ} {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S)
    (T : Jet (ℝ × Space) → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    f.screenSize D.buffer.toBufferSlab (fun q => T (D.buffer.phase.jet q f.θ)) q =
      ENNReal.ofReal ((D.direction f e he).wave.size q f.θ
        (T ((D.direction f e he).wave.jet q f.θ))) := by
  rw [Face.screenSize,(D.same f e he).size hq,(D.same f e he).jet hq]
  rfl

/-- The absolute values of functions of the first order data of the phase. -/
theorem absSize_eq {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (T : Jet (ℝ × Space) → ℝ) :
    Face.absSize (fun q => T (D.buffer.phase.jet q f.θ)) q =
      ENNReal.ofReal |T ((D.direction f e he).wave.jet q f.θ)| := by
  rw [Face.absSize,(D.same f e he).jet hq]
  rfl

variable {t : ℝ} (ht : t ∈ Icc 0 S) (y : X)
include ht

/-- The places of `χ`, `d`, `κ̄` and `ζ` in the list of the signed face. -/
theorem rayFields_eq (i : Fin 4) :
    f.rayFields D.buffer.toBufferSlab i ((D.direction f e he).point (t,y)) =
      ENNReal.ofReal ((D.direction f e he).leaf.length
        ((D.direction f e he).first (![0,4,3,1] i)) (t,y)) := by
  have hl := (D.direction f e he).first_length (y := (t,y)) ⟨ht,mem_univ _⟩
  fin_cases i
  · exact (D.screenSize_eq f e he ht fun j => two j.chi).trans
      (congrArg ENNReal.ofReal (hl 0).symm)
  · exact (D.absSize_eq f e he ht fun j => j.d).trans (congrArg ENNReal.ofReal (hl 4).symm)
  · exact (D.screenSize_eq f e he ht fun j => one j.U).trans
      (congrArg ENNReal.ofReal (hl 3).symm)
  · exact (D.screenSize_eq f e he ht fun j => one j.zeta).trans
      (congrArg ENNReal.ofReal (hl 1).symm)

end Fields

/-- **Lemma** `st:fd093-1:sharp`, with `M_s = K_b`. -/
theorem ray_coefficients :
    (Face.listNorm (f.normQ D.buffer.toBufferSlab) (f.rayFields D.buffer.toBufferSlab) ≤
        ENNReal.ofReal h ∧ h ≤ P.Kb*η) ∧
      (∀ i, f.normQ D.buffer.toBufferSlab (f.rayFields D.buffer.toBufferSlab i) =
        ⨆ y, timeSquare S (f.rayFields D.buffer.toBufferSlab i ∘ f.chart D.buffer.toBufferSlab) y) ∧
      ∀ i y, timeSquare S (f.rayFields D.buffer.toBufferSlab i ∘ f.chart D.buffer.toBufferSlab) y ≤
        ENNReal.ofReal (P.Kb*η) := by
  let e : planeAt f.θ := f.a 0
  have he : ‖e‖ = 1 := f.a.orthonormal.1 0
  have hh : h ≤ P.Kb*η := D.chart.2.trans (min_le_left _ _)
  have hn (i : Fin 4) := (D.norm_first f e he
    (fun t ht y => D.rayFields_eq f e he ht y i)).2
  have hs : Face.listNorm (f.normQ D.buffer.toBufferSlab) (f.rayFields D.buffer.toBufferSlab) =
      (D.direction f e he).raySum := by
    rw [Face.listNorm,Fin.sum_univ_four,hn 0,hn 1,hn 2,hn 3]
    rfl
  have h₁ : Face.listNorm (f.normQ D.buffer.toBufferSlab) (f.rayFields D.buffer.toBufferSlab) ≤
      ENNReal.ofReal h := hs.trans_le (D.direction f e he).raySum_le
  have h₂ (i : Fin 4) : f.normQ D.buffer.toBufferSlab (f.rayFields D.buffer.toBufferSlab i) =
      ⨆ y, timeSquare S (f.rayFields D.buffer.toBufferSlab i ∘
        f.chart D.buffer.toBufferSlab) y := by
    rw [hn i,PlaneEnergy.Q]
    refine (Equiv.neg X).iSup_congr fun y => ?_
    rw [timeSquare_eq]
    refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)).trans
      (PlaneEnergy.extended_norm (fun t => (D.direction f e he).leaf.length_nonneg _ (t,y)) 2)
    change f.rayFields D.buffer.toBufferSlab i (f.chart D.buffer.toBufferSlab (t,-y)) = _
    rw [D.chart_eq f e he ht,neg_neg]
    exact D.rayFields_eq f e he ht y i
  refine ⟨⟨h₁,hh⟩,h₂,fun i y => ?_⟩
  refine (le_iSup _ y).trans ((h₂ i).symm.le.trans (le_trans ?_ (h₁.trans
    (ENNReal.ofReal_le_ofReal hh))))
  exact Finset.single_le_sum
    (f := fun i => f.normQ D.buffer.toBufferSlab (f.rayFields D.buffer.toBufferSlab i))
    (fun _ _ => zero_le) (Finset.mem_univ i)

end AngularPrefix

end Curvature.Optical.Buffer
