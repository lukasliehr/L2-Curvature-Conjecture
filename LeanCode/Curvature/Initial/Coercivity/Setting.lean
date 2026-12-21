import Curvature.Analysis.MixedProduct.Open
import Curvature.Initial.Coercivity.Setting.Fourier
import Curvature.Initial.Coercivity.Setting.Chain
import Curvature.Initial.CapArea.Smooth

/-!
# The common chordal chart for the diagonal term

Definition 59.1 (`st:initial-coercivity:setting`). The centre and
all of its orthonormal frames are quantified after a single real
constant. The estimate uses the sum of the intrinsic derivative
lengths through the requested order, with no undifferentiated term.
-/

open Filter Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Coercivity
open Angular (Sphere Space planeAt)
open CapArea (Frame frame Plane disk chart)
open Sobolev (axis MultiIndex directional coordinateDirections)

theorem one_eval (F : Sphere → ℝ) {w : Sphere} (v : planeAt w) :
    |jet F 1 w.val ![v.val]| ≤ size F 1 w * ‖v‖ := by
  have he := evaluation (frame w) (jet F 1 w.val) ![v]
  rw [Fin.prod_univ_one] at he
  exact he

theorem two_eval (F : Sphere → ℝ) {w : Sphere} (u v : planeAt w) :
    |jet F 2 w.val ![u.val,v.val]| ≤ size F 2 w * (‖u‖ * ‖v‖) := by
  have he := evaluation (frame w) (jet F 2 w.val) ![u,v]
  rw [Fin.prod_univ_two] at he
  have hh : (fun i => (![u,v] i).val) = ![u.val,v.val] := by
    funext i
    fin_cases i <;> rfl
  rw [hh] at he
  exact he

theorem uniform (e : ℝ) (he : 1 ≤ e) : e ≤ 3 * e^3 ∧ e * e ≤ 3 * e^3 := by
  have h₀ := zero_le_one.trans he
  have h₁ := pow_le_pow_right₀ he (by decide : 1 ≤ 3)
  have h₂ := pow_le_pow_right₀ he (by decide : 2 ≤ 3)
  rw [pow_one] at h₁
  rw [sq] at h₂
  constructor <;> linarith [pow_nonneg h₀ 3]

theorem coordinate_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {w : Sphere} (b : Frame w) (F : Sphere → ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 2 F → ∀ v ∈ smallDisk,
      (∀ i : Fin 2, |velocity (F ∘ chart b) (axis i) v| ≤ C * size F 1 (chart b v)) ∧
      ∀ i j : Fin 2, |velocity (velocity (F ∘ chart b) (axis j)) (axis i) v| ≤
        C * (size F 1 (chart b v) + size F 2 (chart b v)) := by
  obtain ⟨L,hL,h⟩ := velocities
  let C := 3 * L^3
  obtain ⟨h₁,h₂⟩ := uniform L hL
  refine ⟨C,hL.trans h₁,?_⟩
  intro w b F hf v hv
  have hy := disk_subset hv
  have ht (i : Fin 2) : ‖tangent b hy (axis i)‖ ≤ L := (h b v hv).1 i
  have ha (i j : Fin 2) : ‖acceleration b (axis i) (axis j) v‖ ≤ L :=
    (project_le _ _).trans ((h b v hv).2 i j)
  constructor
  · intro i
    rw [first_jet b hf hy,mul_comm C]
    exact (one_eval F (tangent b hy (axis i))).trans
      (mul_le_mul_of_nonneg_left ((ht i).trans h₁) (size_nonneg ..))
  intro i j
  rw [second_jet b hf hy,mul_add,add_comm (C * _),mul_comm C,mul_comm C]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (two_eval F (tangent b hy (axis i)) (tangent b hy (axis j))).trans
      (mul_le_mul_of_nonneg_left ((mul_le_mul (ht i) (ht j)
        (norm_nonneg _) (zero_le_one.trans hL)).trans h₂) (size_nonneg ..))
  · exact (one_eval F (acceleration b (axis i) (axis j) v)).trans
      (mul_le_mul_of_nonneg_left ((ha i j).trans h₁) (size_nonneg ..))

theorem cap_estimate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {w : Sphere} (b : Frame w) (F : Sphere → ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 2 F → ∀ v : Plane, ‖v‖ ≤ π/2 → ∀ β : MultiIndex 2,
      (∑ i, β i) ∈ Icc 1 2 →
      |directional (coordinateDirections β) (F ∘ chart b) v| ≤
        C * ∑ j ∈ Finset.Icc 1 (∑ i, β i), size F j (chart b v) := by
  obtain ⟨C,hC,h⟩ := coordinate_bounds
  refine ⟨C,hC,?_⟩
  intro w b F hf v hv β hb
  have hy : v ∈ smallDisk := mem_closedBall_zero_iff.mpr hv
  have hl := Sobolev.coordinateDirections_length β
  have he := Sobolev.coordinateDirections_perm (Mixed.word β)
  rw [Mixed.multiplicity_word] at he
  have hc : ContDiffOn ℝ 2 (F ∘ chart b) disk :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
      ((CapArea.chart_smooth b).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))
  rw [Sobolev.directional_perm isOpen_ball hc (hl.trans_le hb.2) he.symm (disk_subset hy)]
  have hw : (Mixed.word β).length = ∑ i, β i := by
    simpa only [List.length_map] using he.length_eq.trans hl
  obtain ⟨i,l,heq⟩ := List.exists_cons_of_ne_nil (show Mixed.word β ≠ [] from
    fun hz => by rw [hz,List.length_nil] at hw; have := hb.1; omega)
  rw [heq,List.length_cons] at hw
  rw [heq,← hw]
  rcases l with _|⟨j,l⟩
  · simpa only [List.length_nil,Finset.Icc_self,Finset.sum_singleton] using!
      (h b F hf v hy).1 i
  · have hn := hb.2
    rw [List.length_cons] at hw
    have hz : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    change _ ≤ C * ∑ j ∈ Finset.Icc 1 2, size F j (chart b v)
    rw [show Finset.Icc 1 2 = ({1,2} : Finset ℕ) by decide,Finset.sum_pair (by decide : (1:ℕ) ≠ 2)]
    exact (h b F hf v hy).2 i j

end Curvature.Initial.Coercivity
