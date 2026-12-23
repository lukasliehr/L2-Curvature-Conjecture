import Curvature.Optical.FixedFace.Ordinary.Scalars
import Curvature.Optical.PlaneEnergy.Hodge

/-!
# Divergence and curl on the face in the screen frame

For `st:first-optical:fixed-ordinary:energy`. In an orthonormal section basis the divergence and
the alternating derivative of the section lemma are the sums and differences of the entries of the
section gradient, so the Codazzi and torsion rows apply to them.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open DivCurl (arrayNorm)
open Heat.Plane (X)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)
open Strategy (entry_le_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Basis

variable {K s : ℝ} {H : PlaneEnergy K s} {r : ℕ} {z : Base} {b : Fin 2 → X}
  (hb : ∀ i j, (H.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0)

include hb

private theorem exists_basis : ∃ e : Basis (Fin 2) ℝ X, ⇑e = b := by
  have hl : LinearIndependent ℝ b := by
    refine linearIndependent_iff'.mpr fun S c hc i hi => ?_
    have h := congrArg (fun y => (H.P z.1).g z.2 (b i) y) hc
    simpa [hb,hi] using h
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hl (by simp [X]),by simp⟩

omit hb in
private theorem form_components (e : Basis (Fin 2) ℝ X) (U : Tensor X 0 r) (w : Fin r → Fin 2) :
    form U (e ∘ w) = Tensor.components e 0 r U (Fin.elim0,w) := by
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  rfl

theorem ext_entry (F : SlabField 0 (r+1)) (i j : Fin 2) (w : Fin r → Fin 2) :
    form (H.ext F z) (b ∘ Fin.cons i (Fin.cons j w)) =
      form (H.gradient F z) (b ∘ Fin.cons i (Fin.cons j w)) -
        form (H.gradient F z) (b ∘ Fin.cons j (Fin.cons i w)) := by
  obtain ⟨e,rfl⟩ := exists_basis hb
  simp only [form_components]
  exact H.ext_components F z e i j w

theorem div_entry (F : SlabField 0 (r+1)) (w : Fin r → Fin 2) : form (H.div F z) (b ∘ w) =
    ∑ i, form (H.gradient F z) (b ∘ Fin.cons i (Fin.cons i w)) := by
  obtain ⟨e,rfl⟩ := exists_basis hb
  simp only [form_components]
  exact H.div_ortho F z e hb w

theorem length_bound {F : SlabField 0 r} {M : ℝ} (h : ∀ w : Fin r → Fin 2,
    |form (F z) (b ∘ w)| ≤ M) : H.length F z ≤ 2^r * M := by
  rw [PlaneEnergy.length,norm_array hb]
  refine (norm_le_card h).trans (le_of_eq ?_)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  norm_num

/-- The pairing of two fields in an orthonormal section basis. -/
theorem pair_entries (F G : SlabField 0 r) : H.pair F G z =
    ∑ w : Fin r → Fin 2, form (F z) (b ∘ w) * form (G z) (b ∘ w) := by
  obtain ⟨e,rfl⟩ := exists_basis hb
  have h : ∀ i j, H.flat z (e i) (e j) = if i = j then 1 else 0 := hb
  rw [PlaneEnergy.pair,Tensor.metricPair_ortho h,Fintype.sum_prod_type,Fintype.sum_unique]
  simp only [form_components]
  rfl

theorem pair_bound (F G : SlabField 0 r) : |H.pair F G z| ≤ H.length F z * H.length G z := by
  rw [pair_entries hb,PlaneEnergy.length,PlaneEnergy.length,norm_array hb,norm_array hb,arrayNorm,
    arrayNorm,← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Along a unit section vector the derivative is at most the section gradient. -/
theorem cov_bound (F : SlabField 0 r) (i : Fin 2) :
    H.length (H.cov F (0,b i)) z ≤ H.length (H.gradient F) z := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [length_gradient F hb]
  exact Finset.single_le_sum (f := fun i => Tensor.metricNorm (H.flat z) (H.cov F (0,b i) z) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Basis

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base} (hz : z ∈ domain s)

local notation "𝔭" => C.faceIn v z
local notation "φ" => screenFrame C v hs z
set_option quotPrecheck false in
local notation "𝔢" => (C.cylinder v hs).axes z

include hz

theorem gradient_form {r : ℕ} {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) (i : Fin 2) (w : Fin r → Fin 2) :
    form ((C.plane v hs).gradient (C.faceField v R) z) (𝔢 ∘ Fin.cons i w) =
      C.nablaP R 𝔭 (0,φ i) fun l => φ (w l) := by
  have h : form ((C.plane v hs).gradient (C.faceField v R) z) (Fin.cons (𝔢 i) fun l => 𝔢 (w l)) =
      C.nablaP R 𝔭 (0,φ i) fun l => φ (w l) := C.gradient_face v hs hR hz _ _
  rw [← h]
  exact congrArg _ (funext fun l => Fin.cases rfl (fun l => rfl) l)

theorem gradient_one {a : ChartPoint → ChartSpace →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ a (Lapse.slab S)) (i j : Fin 2) :
    |C.nablaP (fun y => one (a y)) 𝔭 (0,φ i) ![φ j]| ≤
      (C.plane v hs).length ((C.plane v hs).gradient (C.faceField v fun y => one (a y))) z := by
  have h := C.entry_gradient v hs hz (one_smooth ha) i fun _ => j
  rwa [vec_one fun l : Fin 1 => φ ((fun _ => j) l)] at h

theorem gradient_two {Q : ChartPoint → Chart.Form ChartSpace}
    (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) (i j l : Fin 2) :
    |C.nablaP (fun y => two (Q y)) 𝔭 (0,φ i) ![φ j,φ l]| ≤
      (C.plane v hs).length ((C.plane v hs).gradient (C.faceField v fun y => two (Q y))) z := by
  have h := C.entry_gradient v hs hz (two_smooth hQ) i ![j,l]
  rwa [vec_two fun k : Fin 2 => φ (![j,l] k)] at h

/-- The length of a section gradient from a bound of its entries. -/
theorem gradient_bound {Q : ChartPoint → Chart.Form ChartSpace}
    (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) {M : ℝ}
    (h : ∀ i j l, |C.nablaP (fun y => two (Q y)) 𝔭 (0,φ i) ![φ j,φ l]| ≤ M) :
    (C.plane v hs).length ((C.plane v hs).gradient (C.faceField v fun y => two (Q y))) z ≤
      8 * M := by
  refine (length_bound (C.plane_axes v hs hz) (M := M) fun w => ?_).trans (by norm_num)
  rw [← Fin.cons_self_tail w,C.gradient_form v hs hz (two_smooth hQ),
    vec_two fun l : Fin 2 => φ (Fin.tail w l)]
  exact h _ _ _

/-- The divergence of a covector field on the face. -/
theorem div_one {a : ChartPoint → ChartSpace →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ a (Lapse.slab S)) :
    (C.plane v hs).length ((C.plane v hs).div (C.faceField v fun y => one (a y))) z ≤
      |∑ l, C.nablaP (fun y => one (a y)) 𝔭 (0,φ l) ![φ l]| := by
  refine (length_bound (C.plane_axes v hs hz) fun w => le_of_eq ?_).trans (by rw [pow_zero,one_mul])
  rw [div_entry (C.plane_axes v hs hz)]
  refine congrArg abs (Finset.sum_congr rfl fun l _ => ?_)
  rw [C.gradient_form v hs hz (one_smooth ha),vec_one fun i : Fin 1 =>
    φ ((Fin.cons l w : Fin 1 → Fin 2) i)]
  rfl

/-- The divergence of a form field on the face. -/
theorem div_two {Q : ChartPoint → Chart.Form ChartSpace} (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S))
    {M : ℝ} (h : ∀ i, |∑ l, C.nablaP (fun y => two (Q y)) 𝔭 (0,φ l) ![φ l,φ i]| ≤ M) :
    (C.plane v hs).length ((C.plane v hs).div (C.faceField v fun y => two (Q y))) z ≤ 2 * M := by
  refine (length_bound (C.plane_axes v hs hz) (M := M) fun w => ?_).trans (by norm_num)
  rw [div_entry (C.plane_axes v hs hz)]
  refine le_of_eq_of_le (congrArg abs (Finset.sum_congr rfl fun l _ => ?_)) (h (w 0))
  rw [C.gradient_form v hs hz (two_smooth hQ),vec_two fun i : Fin 2 =>
    φ ((Fin.cons l w : Fin 2 → Fin 2) i)]
  rfl

/-- The curl of a covector field on the face. -/
theorem ext_one {a : ChartPoint → ChartSpace →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ a (Lapse.slab S)) :
    (C.plane v hs).length ((C.plane v hs).ext (C.faceField v fun y => one (a y))) z ≤
      4 * |C.nablaP (fun y => one (a y)) 𝔭 (0,φ 0) ![φ 1] -
        C.nablaP (fun y => one (a y)) 𝔭 (0,φ 1) ![φ 0]| := by
  refine (length_bound (C.plane_axes v hs hz)
    (M := |C.nablaP (fun y => one (a y)) 𝔭 (0,φ 0) ![φ 1] -
      C.nablaP (fun y => one (a y)) 𝔭 (0,φ 1) ![φ 0]|) fun w => ?_).trans (by norm_num)
  have hw : w = Fin.cons (w 0) (Fin.cons (w 1) Fin.elim0) :=
    funext fun i => by fin_cases i <;> rfl
  have hv (j : Fin 2) : (fun i : Fin 1 => φ ((Fin.cons j Fin.elim0 : Fin 1 → Fin 2) i)) = ![φ j] :=
    vec_one _
  rw [hw,ext_entry (C.plane_axes v hs hz),C.gradient_form v hs hz (one_smooth ha),
    C.gradient_form v hs hz (one_smooth ha),hv,hv]
  generalize w 0 = i
  generalize w 1 = j
  fin_cases i <;> fin_cases j
  · simp
  · exact le_rfl
  · exact (abs_sub_comm _ _).le
  · simp

end Charts
end Curvature.Optical.FixedFace
