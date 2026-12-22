import Curvature.Initial.CoreAgreement.Bound

/-!
# Assembly of Euclidean component estimates on the core

Take the actual spatial derivative of each graph component before
restriction. A measurable scalar majorant for each entry suffices
for the nested Euclidean norms.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}
open scoped ENNReal
open ForcedStrip
open ForcedStrip.Norms (stripLp stripSup magnitude leafLp mixedH leafH)
open SelectedCartesian (inner FirstBounds)
open Continuity (dV length)

variable {C B K : ℝ} {q : ℝ≥0∞}


variable {E : Type*} [NormedAddCommGroup E]

def Via (f : Ambient → E) (C ε : ℝ) :=
  ∃ Y : Ambient → ℝ, Bound 2 Y C ε ∧ ∀ x ∈ core, ‖f x‖ ≤ Y x

namespace Via
variable {f b : Ambient → E}

theorem point (hc : 0 ≤ C) (he : 0 ≤ ε) (h : ∀ x ∈ core, ‖f x‖ ≤ C*ε) :
    Via f (C * volumeCost 2) ε :=
  ⟨_,Bound.constant 2 hc he,h⟩

theorem estimate (h : Via f C ε) : eLpNorm f 2 inner ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨Y,hY,hy⟩ := h
  exact (eLpNorm_mono_ae_real
    ((ae_restrict_mem (μ := volume) core_open.measurableSet).mono hy)).trans hY.estimate

theorem congr (h : Via f C ε) (he : EqOn f b core) : Via b C ε := by
  obtain ⟨Y,hY,hy⟩ := h
  exact ⟨Y,hY,fun _ hx => (congrArg norm (he hx).symm).trans_le (hy _ hx)⟩

theorem enlarge (h : Via f C ε) (hc : C ≤ B) (he : 0 ≤ ε) : Via f B ε := by
  obtain ⟨Y,hY,hy⟩ := h
  exact ⟨Y,⟨hY.positive.trans hc,hY.measurable,hY.estimate.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc he))⟩,hy⟩

variable {ι : Type} [Fintype ι]

theorem array {V : Ambient → PiLp 2 (fun _ : ι => E)}
    (hc : 0 ≤ C) (h : ∀ i, Via (fun x => V x i) C ε) :
    Via V (Fintype.card ι * C) ε := by
  choose Y hY hy using h
  refine ⟨∑ i, Y i,⟨by positivity,Finset.aestronglyMeasurable_sum _ (fun i _ =>
    (hY i).measurable),?_⟩,?_⟩
  · refine (eLpNorm_sum_le (s := Finset.univ) (fun i _ => (hY i).measurable)
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((Finset.sum_le_sum (fun i _ => (hY i).estimate)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  · intro x hx
    rw [Finset.sum_apply]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hy i x hx))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem components {V : Ambient → EuclideanSpace ℝ ι} (hs : ContDiff ℝ ∞ V)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (h : ∀ i, Via (fun x => V x i) C ε)
    (hd : ∀ (j : Fin 3) i, Via (fun x =>
      fderiv ℝ (fun y => V y i) x (axis j)) C ε) :
    FirstBounds inner V (3 * (Fintype.card ι * C)) ε := by
  have ha := array (V := V) hc h
  refine ⟨(ha.enlarge (le_mul_of_one_le_left (by positivity) (by norm_num)) he).estimate,?_⟩
  have hm (j : Fin 3) : Via (fun y => classicalGradient V y j) (Fintype.card ι * C) ε := by
    refine array hc fun i => (hd j i).congr ?_
    intro x _
    exact DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv) (axis j)
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    (array (V := classicalGradient V) (by positivity) hm).estimate

end Via
end Curvature.Initial.CoreAgreement
