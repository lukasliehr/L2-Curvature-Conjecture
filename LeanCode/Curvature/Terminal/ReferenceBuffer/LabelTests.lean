import Curvature.Coulomb.TimeRecord.LeafSolution
import Curvature.Coulomb.TimeRecord.Record
import Curvature.Terminal.InitialEnd
import Curvature.Terminal.ReferenceBuffer.LabelArrays

/-!
# The potential of a slab in normal labels

Step 3 of the proof of Theorem `st:a20-reference-buffer:main`, the hypotheses of Proposition
`st:preliminaries:reference-initial:bounds`. In the labels every independent entry of the
slice-normalized potential satisfies the compact test equation of Lemma `st:fd038-2:potential-array`
on every leaf, with the source `∑ ε_{ijl} e_j((A_l)_{αβ})` and the volume `ρ dx`. The memberships of
the temporal connection, of B and of TB do not depend on the arrangement of the indices.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Bel (ChartPoint)
open Connection.Temporal (SlabFrame shapeTrace)
open Coulomb.Initial (leafGram)
open Coulomb.TimeRecord (LeafEnergy)
open Harmonic (X)
open LowReference (arrayField)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (setting_conn setting_ds setting_temporalEntries setting_timeArray
  slice_smooth)
open Optical.Lapse.Labels (framed)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Sobolev (classicalGradient)
open Strategy (Slab)

local notation "A₄" => 𝓡∂ 4

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The temporal connection entries with an additional trivial index have the same norms. -/
theorem temporal_memberships {a : ℝ} (B : Framed a) {r : ℝ}
    (h₁ : MemLp (fun x : X => arrayField B.pairs₀ (r,x)) 6 volume)
    (h₂ : MemLp (classicalGradient fun x : X => arrayField B.pairs₀ (r,x)) 2 volume) :
    MemLp (fun x : X => arrayField (fun k : Unit × Strategy.Pair => B.pairs₀ k.2) (r,x)) 6
        volume ∧
      MemLp (classicalGradient fun x : X =>
        arrayField (fun k : Unit × Strategy.Pair => B.pairs₀ k.2) (r,x)) 2 volume := by
  let e : EuclideanSpace ℝ Strategy.Pair ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Unit × Strategy.Pair) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.punitProd _).symm
  have he : (fun x : X => arrayField (fun k : Unit × Strategy.Pair => B.pairs₀ k.2) (r,x)) =
      e ∘ fun x : X => arrayField B.pairs₀ (r,x) := rfl
  rw [he,InitialEnd.gradient_isometry]
  exact ⟨e.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h₁,
    (LinearIsometryEquiv.piLpCongrRight 2
      fun _ : Fin 3 => e).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h₂⟩

section Labels

universe u

variable {S : Slab.{u}} {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {V : Fin 3 × Strategy.Pair → S.M → ℝ} {Λ : ℝ}

/-- The compact test equation of an independent entry of the potential in the labels. -/
theorem label_tests (hm : (framed P S.setting).Maximal) (hV : S.SmoothPotential V) (hΛ : 1 ≤ Λ)
    (hc : ∀ s ∈ Icc 0 S.τ, MetricWeights.Comparable ((framed P S.setting).leafMetric s) Λ)
    (s : (framed P S.setting).times) (i : Fin 3) (ab : Strategy.Pair) {v : X → ℝ}
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    ∫ x, ⟪euclideanOperator (Elliptic.ScalarChart.q
        (leafGram (framed P S.setting).slabMetric s) x)
      (classicalGradient (fun y : X => arrayField (fun k z => V k (F z)) (s.val,y) (i,ab)) x),
        classicalGradient v x⟫ =
    ∫ x, Elliptic.ScalarChart.ρ (leafGram (framed P S.setting).slabMetric s) x *
      (∑ j, ∑ l, WeylArray.epsilon i j l * (Framed.setting hm).d
        (fun q => (Framed.setting hm).spatialEntries q (l,ab)) (s,x) j) * v x := by
  let B := framed P S.setting
  have hs : (s:ℝ) ∈ Icc 0 S.τ := s.property
  have h₁ := Coulomb.TimeRecord.leafPoisson_of_weak (B := B) (S.riemannian s)
    (leafLabel S P s) hΛ (hc s hs) hs (leafLabel_metric S P s) (hV.potential s hs (i,ab)).solution
  obtain ⟨w,hw,he⟩ := (LowReference.leafPoisson_iff B hs).mp h₁
  have hg := Recovery.LapseStep.gradient_of_smooth
    (slice_smooth (label_smooth P hV.smooth (i,ab)) hs) hw
  refine Eq.trans (integral_congr_ae ?_) ((he ⟨v,hv,hk,subset_univ _⟩).trans
    (integral_congr_ae (.of_forall fun x => ?_)))
  · filter_upwards [hg] with x hx
    rw [Elliptic.QuotientEnergy.act,hx]
    rfl
  · refine congrArg (· * v x) (congrArg (B.density (s,x) * ·) ?_)
    refine (curl_label S P (i,ab) (z := (s.val,x)) ⟨hs,mem_univ _⟩).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      congrArg (WeylArray.epsilon i j l * ·) ?_
    have h₂ : (fun q => (Framed.setting hm).spatialEntries q (l,ab)) =
        B.conn l.succ ab.val.1 ab.val.2 ∘ incl :=
      funext fun q => setting_conn (hm := hm) l.succ ab.val.1 ab.val.2 q
    rw [h₂]
    exact (setting_ds (hm := hm) (s,x) (B.conn_smooth l.succ ab.val.1 ab.val.2) j).symm

/-- The potential and its derivative by the unit normal in the labels. -/
theorem label_energies (hm : (framed P S.setting).Maximal) (hV : S.SmoothPotential V)
    (s : (framed P S.setting).times) (k : Fin 3 × Strategy.Pair)
    (he : LeafEnergy S F s (V k) ∧ LeafEnergy S F s (S.setting.T (V k))) :
    MemLp (fun x : X => arrayField (fun k z => V k (F z)) (s.val,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => arrayField (fun k z => V k (F z)) (s.val,x) k) 2
        volume ∧
      MemLp (fun x : X => (Framed.setting hm).timeArray
        (arrayField (fun k z => V k (F z)) ∘ incl) (s,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => (Framed.setting hm).timeArray
        (arrayField (fun k z => V k (F z)) ∘ incl) (s,x) k) 2 volume := by
  have h₁ : (fun x : X => (Framed.setting hm).timeArray
      (arrayField (fun k z => V k (F z)) ∘ incl) (s,x) k) =
        fun x => S.setting.T (V k) (F (s.val,x)) := by
    funext x
    rw [setting_timeArray (label_smooth P hV.smooth)]
    exact LabelArray.time (P := P) (W := fun k z => V k (F z)) (fun _ _ _ => rfl) hV.smooth k _
      ⟨s.property,mem_univ _⟩
  rw [h₁]
  exact ⟨he.1.1,he.1.2,he.2.1,he.2.2⟩

include P in
/-- The potential in the labels is a smooth array on the closed slab. -/
theorem label_array_smooth (hV : ∀ k, SmoothScalar A₄ (V k)) :
    Bel.ChartSmooth (slab S.τ) (arrayField fun k z => V k (F z)) :=
  (LowReference.smooth_iff S.positive).mpr ((contDiffOn_piLp 2).mpr (label_smooth P hV))

end Labels

end Curvature.Terminal.ReferenceBuffer
