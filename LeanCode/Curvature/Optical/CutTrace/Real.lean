import Curvature.Optical.CutTrace.Real.Assemble

/-!
# Real Sobolev realization of the classical slice distributions

Use the opposite-order test norm without assuming the functions
themselves are in spatial L². The vector statement covers all six
curvature entries in a single real space and preserves the exact norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X coordinateH coordinateLp complexBasis)
open Sobolev (Hs Complexified)
open Sobolev.Complexified (embed conjugate)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply complexInjection_injective)
open Initial.ForcedStrip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {a : ℝ}

set_option maxHeartbeats 500000

theorem realizes {f : X → ℝ} (hc : Continuous f) (h : size a f < ⊤) :
    ∃ (hf : LocallyIntegrable f volume) (u : Sharp.ProductEnvelope.RealH a),
      realInjection a u = L1Loc.injection (L1Loc.ofFunction ℝ hf) ∧ ‖u‖ₑ = size a f := by
  let b := OrthonormalBasis.singleton Unit ℝ
  have he (i : Unit) : (fun x => b.repr (f x) i) = f := by
    funext x
    simp [b]
  obtain ⟨u,hu,hn⟩ := realize_basis (a := a) b f hc.locallyIntegrable
    (fun i => by rw [he]; exact h)
  refine ⟨hc.locallyIntegrable,u,hu,?_⟩
  apply ENNReal.rpow_left_injective (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,hn,Fintype.sum_unique,he]

theorem Weak.realizes {B : ℝ} {f : X → ℝ} (h : Weak a f B) :
    ∃ (hf : LocallyIntegrable f volume) (u : Sharp.ProductEnvelope.RealH a),
      realInjection a u = L1Loc.injection (L1Loc.ofFunction ℝ hf) ∧ ‖u‖ₑ = size a f :=
  CutTrace.realizes h.continuous (h.size_le.trans_lt ENNReal.ofReal_lt_top)

theorem realizes_list {f : ι → X → ℝ} (hc : ∀ i, Continuous (f i))
    (h : ∀ i, size a (f i) < ⊤) :
    ∃ (hf : LocallyIntegrable (fun x => WithLp.toLp 2 (fun i => f i x) : X → EuclideanSpace ℝ ι) volume)
      (u : Hs.realSpace a 2 (EuclideanSpace ℝ ι)),
      realInjection a u = L1Loc.injection (L1Loc.ofFunction ℝ hf) ∧ ‖u‖ₑ = listSize a f := by
  let b := EuclideanSpace.basisFun ι ℝ
  let F : X → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 (fun i => f i x)
  have hf : Continuous F :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi hc)
  have he (i : ι) : (fun x => b.repr (F x) i) = f i := by
    funext x
    dsimp only [b]
    rw [EuclideanSpace.basisFun_repr]
  obtain ⟨u,hu,hn⟩ := realize_basis (a := a) b F hf.locallyIntegrable
    (fun i => by rw [he]; exact h i)
  refine ⟨hf.locallyIntegrable,u,hu,?_⟩
  simp only [he] at hn
  rw [listSize,← hn,← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

end Curvature.Optical.CutTrace
