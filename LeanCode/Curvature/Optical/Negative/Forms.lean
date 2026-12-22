import Curvature.Geometry.OpticalBasic.Tensor
import Curvature.Tensor.Vector.Regular
import Curvature.Tensor.Vector.Pairing

/-!
# Screen covectors

For Definition 73.2 (`st:fm098-1:normal-optical-data`) use the same
covariant tensors as for higher ranks. The one-form corresponding to an
ambient vector is extended by projection in its input. Its screen dual
is the projection of that vector, and the screen pairing is evaluation
on the dual.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor

theorem value_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Tensor V 0 1) (X : Fin 1 → V) : value F X = oneFormEquiv V F (X 0) := by
  rw [← insert_oneForm, ← value_scalar _ (Fin.tail X), value_insert, Fin.cons_self_tail]

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

local notation "I" => 𝓘(ℝ,E)

namespace IsForm

variable {s} {q : ℕ} {F G : Field E M 0 q}

theorem add (hF : s.IsForm b F) (hG : s.IsForm b G) : s.IsForm b (F + G) := by
  refine ⟨hF.1.add hG.1, fun p hp => ?_⟩
  letI := tangent_finite I p
  change (s.fibre p).projectForm q (F p + G p) = F p + G p
  rw [map_add]
  exact congrArg₂ (· + ·) (hF.2 p hp) (hG.2 p hp)

theorem neg (hF : s.IsForm b F) : s.IsForm b (-F) := by
  refine ⟨?_, fun p hp => ?_⟩
  · intro c hc i j
    exact (hF.1 c hc i j).neg.congr fun x _ => by simp only [inChart, Pi.neg_apply, map_neg]
  · letI := tangent_finite I p
    change (s.fibre p).projectForm q (-F p) = -F p
    rw [map_neg]
    exact congrArg Neg.neg (hF.2 p hp)

theorem sub (hF : s.IsForm b F) (hG : s.IsForm b G) : s.IsForm b (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

end IsForm

theorem projectForm_one (F : Field E M 0 1) (p : M) :
    oneFormEquiv _ (s.projectForm F p) =
      (oneFormEquiv _ (F p)).comp (s.fibre p).proj := by
  letI := tangent_finite I p
  ext v
  have h := s.projectForm_value F p (fun _ => v)
  rw [value_one, value_one] at h
  exact h

/-- Lower an ambient vector and restrict the covector to the screen. -/
def lower (X : TangentField E M) : Field E M 0 1 :=
  s.projectForm (fun p => (oneFormEquiv _).symm (hg.flat p (X p)))

theorem lower_apply (X : TangentField E M) (p : M) (v : TangentSpace I p) :
    oneFormEquiv _ (s.lower X p) v = g p (X p) ((s.fibre p).proj v) := by
  rw [lower, s.projectForm_one, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem isForm_lower (b : Basis ι ℝ E) {X : TangentField E M} (hX : SmoothOn X U) :
    s.IsForm b (s.lower X) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hw Y hY
  refine (smooth_pair hg ho (hX.mono hw) (hY 0)).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [value_one, LinearEquiv.apply_symm_apply]
  rfl

/-- The extension of the differential restricted to the screen. -/
def dP (u : M → ℝ) : Field E M 0 1 := s.lower (gradient I g u)

theorem dP_apply (u : M → ℝ) (p : M) (x : TangentSpace I p) :
    oneFormEquiv _ (s.dP u p) x = mvfderiv I u p ((s.fibre p).proj x) := by
  rw [dP, s.lower_apply, hg.gradient_pairing]

theorem dP_on (u : M → ℝ) (x : (s.fibre p).plane) :
    oneFormEquiv _ (s.dP u p) x.val = mvfderiv I u p x.val := by
  rw [s.dP_apply, Screen.proj_eq _ x.property]

theorem isForm_dP (b : Basis ι ℝ E) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U) :
    s.IsForm b (s.dP u) := s.isForm_lower b (smooth_gradient hg s.isOpen hu)

/-- Raise a screen one-form, represented by any ambient extension. -/
def sharp (F : Field E M 0 1) : TangentField E M :=
  s.project (fun p => (hg.flat p).symm (oneFormEquiv _ (F p)))

theorem sharp_mem (hp : p ∈ U) (F : Field E M 0 1) : s.sharp F p ∈ (s.fibre p).plane :=
  (s.validAt hp).proj_mem _

theorem sharp_pair (F : Field E M 0 1) (x : (s.fibre p).plane) :
    g p (s.sharp F p) x.val = oneFormEquiv _ (F p) x.val :=
  Screen.Valid.sharp_pair (s := s.fibre p) (oneFormEquiv _ (F p)) x

theorem sharp_eq (hp : p ∈ U) (F : Field E M 0 1) :
    letI := tangent_finite I p
    (s.validAt hp).screenFlat.symm ((oneFormEquiv _ (F p)).comp (s.fibre p).plane.subtype) =
      ⟨s.sharp F p, s.sharp_mem hp F⟩ :=
  letI := tangent_finite I p
  (s.validAt hp).sharp _

private theorem raise_vector {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 1) :
    vectorEquiv V ((Tensor.lower (r := 0) (s := 0) L 0 0).symm F) =
      L.symm (oneFormEquiv V F) := by
  have he : F = elementary Fin.elim0 (fun _ => oneFormEquiv V F) := by
    apply (oneFormEquiv V).injective
    simp
  rw [he, raise_elementary, vectorEquiv_elementary, Fin.insertNth_apply_same,
    oneFormEquiv_elementary]

theorem isVector_sharp {F : Field E M 0 1} (hF : RegularOn b ∞ F U) :
    s.IsVector (s.sharp F) := by
  apply s.isVector_project
  have he : (fun p => (hg.flat p).symm (oneFormEquiv _ (F p))) =
      vectorFieldEquiv E M ((hg.lowerSlot 0 0).symm F) :=
    funext fun _ => (raise_vector _ _).symm
  rw [he]
  exact (regularOn_vectorFieldEquiv_iff b (k := ∞) (by simp) s.isOpen _).mpr
    (hg.smooth_raiseSlot b _ _ hF)

theorem sharp_lower (hp : p ∈ U) (X : TangentField E M) :
    s.sharp (s.lower X) p = s.project X p := by
  dsimp only [sharp, lower, project]
  rw [s.projectForm_one, LinearEquiv.apply_symm_apply]
  let h := s.validAt hp
  change (s.fibre p).proj ((s.fibre p).flat.symm
    (((s.fibre p).flat (X p)).comp (s.fibre p).proj)) = _
  rw [h.inverse_proj, LinearEquiv.symm_apply_apply, h.proj_proj]

theorem pair_sharp (hp : p ∈ U) (F G : Field E M 0 1) :
    s.pair F G p = oneFormEquiv _ (F p) (s.sharp G p) := by
  letI := tangent_finite I p
  rw [pair, metricPair_oneForm, s.projectForm_one, s.projectForm_one, LinearMap.comp_apply]
  let h := s.validAt hp
  change oneFormEquiv _ (F p) ((s.fibre p).proj ((s.fibre p).flat.symm
    ((oneFormEquiv _ (G p)).comp (s.fibre p).proj))) = _
  rw [h.inverse_proj, h.proj_proj]
  rfl

end ScreenField
end Curvature.Optical
