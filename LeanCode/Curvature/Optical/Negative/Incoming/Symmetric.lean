import Curvature.Optical.Negative.Incoming.Operations
import Curvature.Geometry.OpticalTrace

/-!
# Symmetric trace-free projection in a two-dimensional screen

For Lemma 75.43 (`st:fd109-2:incoming-parts`) the trace always
uses the inverse of the screen metric. A single formula computes the
symmetric part of the ordered product in any orthonormal basis.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

theorem TwoScreen.symmetric_product (F G : Fin 2 → Fin 2 → ℝ)
    (hF : ∀ i j, F i j = F j i) (hG : ∀ i j, G i j = G j i) (i j : Fin 2) :
    (∑ k, F i k * G k j) + (∑ k, F j k * G k i) =
      (∑ k, F k k) * G i j + (∑ k, G k k) * F i j +
      ((∑ k, ∑ l, G k l * F k l) - (∑ k, F k k) * (∑ k, G k k)) *
        (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, hF 1 0, hG 1 0] <;> ring

namespace ScreenField

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

theorem trace_sum (hp : p ∈ U) {e : Basis κ ℝ (s.fibre p).plane}
    (he : Observer.OrthoFrame (s.fibre p).gamma e) (F : Tensor.Field E M 0 2) :
    letI := tangent_finite I p
    s.trace F p = ∑ i, bilinear (F p) (e i) (e i) :=
  letI := tangent_finite I p
  (s.validAt hp).trace_sum he _

theorem pair_sum (hp : p ∈ U) {e : Basis κ ℝ (s.fibre p).plane}
    (he : Observer.OrthoFrame (s.fibre p).gamma e) (F G : Tensor.Field E M 0 2) :
    letI := tangent_finite I p
    s.pair F G p = ∑ i, ∑ j, bilinear (F p) (e i) (e j) * bilinear (G p) (e i) (e j) :=
  letI := tangent_finite I p
  (s.validAt hp).pair_two he _ _

theorem trace_outer (hp : p ∈ U) (v w : Tensor.Field E M 0 1) :
    s.trace (s.outer v w) p = s.pair v w p := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := (s.validAt hp).ortho
  let x : (s.fibre p).plane := ⟨_,s.sharp_mem hp w⟩
  have h (i) : e.repr x i = Tensor.oneFormEquiv _ (w p) (e i).val :=
    (he.coord x i).symm.trans (s.sharp_pair w (e i))
  have hs : ∑ i, Tensor.oneFormEquiv _ (w p) (e i).val • (e i).val = s.sharp w p := by
    simpa only [map_sum, map_smul, h] using! congrArg (s.fibre p).plane.subtype (e.sum_repr x)
  rw [s.trace_sum hp he, s.pair_sharp hp, ← hs, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [s.outer_apply, map_smul, smul_eq_mul, mul_comm]

def symmPart (F : Tensor.Field E M 0 2) : Tensor.Field E M 0 2 :=
  s.projectForm fun p =>
    letI := tangent_finite I p
    Tensor.ofBilinear ((1/2 : ℝ) • (bilinear (F p) + (bilinear (F p)).flip))

theorem symmPart_apply (F : Tensor.Field E M 0 2) (x y : (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.symmPart F p) x y = (bilinear (F p) x y + bilinear (F p) y x) / 2 := by
  letI := tangent_finite I p
  rw [symmPart, bilinear_apply, s.projectForm_value, value_bilinear]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Screen.proj_eq _ x.property, Screen.proj_eq _ y.property, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  change 1 / 2 * (bilinear (F p) x y + bilinear (F p) y x) = _
  ring

theorem isForm_symmPart {F : Tensor.Field E M 0 2} (hF : s.IsForm b F) :
    s.IsForm b (s.symmPart F) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hw X hX
  let Y : Fin 2 → TangentField E M := ![X 1,X 0]
  have hY (i) : SmoothOn (Y i) W := by fin_cases i; exact hX 1; exact hX 0
  have H := (smooth_value ho (regular_mono hF.1 hw) hX).add
    (smooth_value ho (regular_mono hF.1 hw) hY)
  refine ((contMDiffOn_const (c := (1/2:ℝ))).mul H).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [value_bilinear, Pi.mul_apply, Pi.add_apply, value_two, value_two]
  rfl

theorem trace_symmPart (hp : p ∈ U) (F : Tensor.Field E M 0 2) :
    s.trace (s.symmPart F) p = s.trace F p := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := (s.validAt hp).ortho
  rw [s.trace_sum hp he, s.trace_sum hp he]
  exact Finset.sum_congr rfl fun i _ => by rw [s.symmPart_apply]; ring

theorem traceFree_apply (hd : finrank ℝ E = 4) (F : Tensor.Field E M 0 2)
    (x y : (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.traceFree F p) x y =
      bilinear (F p) x y - (s.trace F p / 2) * (s.fibre p).gamma x y := by
  letI := tangent_finite I p
  have hg : bilinear (s.gamma p) x y = (s.fibre p).gamma x y := by
    rw [s.gamma_apply, Screen.proj_eq _ x.property, Screen.proj_eq _ y.property]
    rfl
  have hF : bilinear (s.projectForm F p) x y = bilinear (F p) x y := by
    rw [bilinear_apply, s.projectForm_value, value_two]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Screen.proj_eq _ x.property, Screen.proj_eq _ y.property]
  have h (D H : Tensor (TangentSpace I p) 0 2) (c : ℝ) :
      bilinear (D - c • H) x y = bilinear D x y - c * bilinear H x y := by
    simp only [bilinear_apply, value, map_sub, map_smul, smul_eq_mul]
  rw [traceFree, Pi.sub_apply, Pi.smul_apply', h, hg, hF, hd]
  have he : (((4-2:ℕ):ℝ)⁻¹ * s.trace F p) = s.trace F p / 2 := by norm_num; ring
  rw [he]

def stf (F : Tensor.Field E M 0 2) := s.traceFree (s.symmPart F)

theorem isForm_stf {F : Tensor.Field E M 0 2} (hF : s.IsForm b F) :
    s.IsForm b (s.stf F) := s.isForm_traceFree (s.isForm_symmPart hF).1

theorem stf_apply (hp : p ∈ U) (hd : finrank ℝ E = 4) (F : Tensor.Field E M 0 2)
    (x y : (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.stf F p) x y =
      (bilinear (F p) x y + bilinear (F p) y x) / 2 -
      (s.trace F p / 2) * (s.fibre p).gamma x y := by
  letI := tangent_finite I p
  rw [stf, s.traceFree_apply hd, s.symmPart_apply, s.trace_symmPart hp]

end ScreenField
end Curvature.Optical
