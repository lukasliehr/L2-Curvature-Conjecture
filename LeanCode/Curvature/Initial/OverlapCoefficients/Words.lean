import Curvature.Initial.OverlapCoefficients.Jets
import Curvature.Initial.OverlapCoefficients.Chart.Defs
import Curvature.Parabolic.Graph.CoefficientMap.Words

/-!
# Reading individual words and summing the ordered arrays

For the explicit derivatives, the background coefficient is pulled
back by the linear slope projection. Any one slot in its kernel
therefore annihilates the corresponding background derivative.
-/

open Filter Set Matrix Metric
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Curvature.Graph (JetBound)
open Parabolic.Graph
open RicciCoordinates (Mat form coord)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source)
open Sobolev (directional axis)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

section Words
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem directional_at {f : E → V} {x : E} (hf : ContDiffAt ℝ ∞ f x) (l : List E) :
    directional l f x = iteratedFDeriv ℝ l.length f x l.get := by
  obtain ⟨U,hu,h⟩ := hf.contDiffOn (JetBound.finite l.length) (by simp)
  obtain ⟨O,ho,hop,hz⟩ := _root_.mem_nhds_iff.mp hu
  have he := Sobolev.directional_eq_iteratedFDeriv hop (h.mono ho) le_rfl l.get hz
  rw [List.ofFn_get] at he
  exact he

theorem directional_bound {f : E → V} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    {l : List E} (hl : ∀ a ∈ l, ‖a‖ ≤ 1) :
    ‖directional l f x‖ ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  rw [directional_at hf]
  refine ((iteratedFDeriv ℝ l.length f x).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun i _ => hl _ (List.get_mem l i)))

theorem entry_bound {f : E → Mat 2} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (j k : Fin 2) (l : List E) :
    |directional l (fun y => f y j k) x| ≤ ‖directional l f x‖ := by
  change |directional l (coord j k ∘ f) x| ≤ _
  rw [directional_at ((coord j k).contDiff.contDiffAt.comp x hf),directional_at hf,
    (coord j k).iteratedFDeriv_comp_left hf (JetBound.finite _)]
  let M := iteratedFDeriv ℝ l.length f x l.get
  change |M j k| ≤ ‖M‖
  rw [← RicciCoordinates.form_axis M j k]
  have hb := form_bound M (axis j) (axis k)
  rw [Sobolev.norm_axis,Sobolev.norm_axis,mul_one,mul_one] at hb
  exact hb.trans (opNorm_le_frobenius _)

private theorem zero_letter (f : E → V) {l : List E} (h : 0 ∈ l) :
    directional l f = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with ha|hl
    · subst a
      funext y
      simp only [directional,map_zero,Pi.zero_apply]
    · funext y
      rw [directional,ih hl]
      simp

namespace Control
variable {f : Domain → V} {b : Plane → V} {x : Domain} {m : ℕ} {D e : ℝ}
    (h : Control f b x m D e)
include h

theorem word {l : List Domain} (hl : l.length ≤ m) (hv : ∀ v ∈ l, ‖v‖ ≤ 1) :
    ‖directional l f x‖ ≤ D := (directional_bound h.smooth hv).trans (h.bounded _ hl)

theorem change {l : List Domain} (hl : l.length ≤ m) (hv : ∀ v ∈ l, ‖v‖ ≤ 1) :
    ‖directional l (fun y => f y - b (projection y)) x‖ ≤ D * e :=
  (directional_bound (h.smooth.sub (h.background.comp projection.contDiff).contDiffAt) hv).trans
    (h.error _ hl)

theorem explicit {l : List Domain} (hl : l.length ≤ m) (hv : ∀ v ∈ l, ‖v‖ ≤ 1)
    (he : ∃ v ∈ l, v.1.2.2 = 0) : ‖directional l f x‖ ≤ D * e := by
  obtain ⟨v,hv',he⟩ := he
  have hz : directional l (b ∘ projection) x = 0 := by
    rw [Coefficient.directional_pre projection h.background,
      zero_letter b (List.mem_map.mpr ⟨v,hv',he⟩)]
    rfl
  have hb := (h.background.comp projection.contDiff).contDiffAt (x := x)
  rw [directional_at hb] at hz
  have h₀ := h.change hl hv
  change ‖directional l (f - b ∘ projection) x‖ ≤ _ at h₀
  have hsub : ContDiffAt ℝ ∞ (f - b ∘ projection) x := h.smooth.sub hb
  rw [directional_at hsub,iteratedFDeriv_sub_apply
    (h.smooth.of_le (JetBound.finite _)) (hb.of_le (JetBound.finite _)),
    _root_.sub_apply,hz,sub_zero,← directional_at h.smooth] at h₀
  exact h₀

end Control

end Words

theorem unit_direction (v : SpatialRemainders.Index) :
    ‖SpatialRemainders.direction v‖ ≤ 1 := by
  rcases v with (_|i)|(_|i) <;>
    simp [SpatialRemainders.direction,SpatialRemainders.B,SpatialRemainders.Y,
      SpatialRemainders.P,Prod.norm_def]

theorem unit_letter (v : Letter) : ‖letter v‖ ≤ 1 := by
  cases v with
  | inl i => simpa [letter,Prod.norm_def] using unit_direction i
  | inr i => simp [letter,Prod.norm_def]

def factor (m : ℕ) := √((8 : ℝ)^m)

theorem factor_one (m : ℕ) : 1 ≤ factor m :=
  Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))

theorem count_bound {ι : Type} [Fintype ι] {j m : ℕ} (hj : j ≤ m) (hι : Fintype.card ι ≤ 8)
    {B : ℝ} (hb : 0 ≤ B) (u : (Fin j → ι) → ℝ) (hu : ∀ a, |u a| ≤ B) :
    √(∑ a, u a ^ 2) ≤ factor m * B := by
  have hm := zero_le_one.trans (factor_one m)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,factor,Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hu a) 2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (show (Fintype.card ι : ℝ) ≤ 8 by exact_mod_cast hι) j).trans
    (pow_le_pow_right₀ (by norm_num) hj)

variable {c : Choices} {S : Setup c} {p : Parameters S}

def L (p : Parameters S) (m : ℕ) := 2 * factor m * C p m

theorem C_le (p : Parameters S) (m : ℕ) : C p m ≤ L p m :=
  le_mul_of_one_le_left (zero_le_one.trans (C_one p m))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (factor_one m))

theorem L_one (p : Parameters S) (m : ℕ) : 1 ≤ L p m := (C_one p m).trans (C_le p m)

end Curvature.Initial.OverlapCoefficients
