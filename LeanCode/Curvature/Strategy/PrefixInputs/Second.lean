import Curvature.Optical.Lapse.Leaf.Lengths
import Curvature.Strategy.Provisional.Tails.Decay

/-!
# The pointwise bound on the second form

For `st:fd152-4:prefix-inputs`. The exterior estimates bound the entries of k on the annuli `A_j`,
`j ≥ J`, by `a_j`, and `a_j` is bounded because `Σ 2^{3j}a_j²` converges. On the closed ball of
radius `2^J` the bound follows from continuity and compactness. The two contractions with the
inverse metric cost the comparison `Λ` of the exterior data.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open DivCurl (arrayNorm)
open Green.LogLapse (K)
open Initial.Annulus (CutoffInput Parameters)
open Initial.Cap (ordered ordered_zero)
open Optical.Lapse (slab)
open Optical.NormalData (plus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ}

/-- The numbers `a_j` of exterior data have a common bound. -/
theorem ExteriorData.exists_bound {T : Dispersive.Rays.TransportedDatum S}
    (E : ExteriorData P D hs Λ T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, E.a j ≤ C := by
  refine ⟨√(∑' j, 2^(3*j) * E.a j^2),Real.sqrt_nonneg _,fun j => ?_⟩
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (E.summable.le_tsum j fun i _ => by positivity))
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two)

/-- Outside the ball of radius `2^J` every point lies in an annulus of index at least J. -/
theorem exists_annulus {J : ℕ} {x : Space} (hx : 2^J ≤ ‖x‖) : ∃ j, J ≤ j ∧ x ∈ annulus j := by
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hx) one_lt_two
  refine ⟨j,?_,h₁,h₂.le⟩
  exact Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).mp (hx.trans_lt h₂))

/-- The components of a form in three vectors of length at most `√Λ`. -/
theorem components_le (F : Chart.Form Space) (v : Fin 3 → Space) (hΛ : 0 ≤ Λ)
    (hv : ∀ i, ‖v i‖ ≤ √Λ) :
    (arrayNorm fun q : Fin 3 × Fin 3 => F (v q.1) (v q.2)) ≤ 3 * (Λ * ‖entries F‖) := by
  have h₀ : 0 ≤ Λ * ‖entries F‖ := mul_nonneg hΛ (norm_nonneg _)
  have he (q : Fin 3 × Fin 3) : |F (v q.1) (v q.2)| ≤ Λ * ‖entries F‖ := by
    refine (Tails.form_le_entries F (v q.1) (v q.2)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hv q.1) (hv q.2) (norm_nonneg _)
      (Real.sqrt_nonneg _)) (norm_nonneg _)).trans_eq ?_
    rw [Real.mul_self_sqrt hΛ,mul_comm]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ =>
    (sq_abs (F (v q.1) (v q.2))).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (he q) 2))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  have h₉ : ((3 * 3 : ℕ) : ℝ) * (Λ * ‖entries F‖)^2 = (3 * (Λ * ‖entries F‖))^2 := by
    push_cast
    ring
  rw [h₉,Real.sqrt_sq (by positivity)]

/-- The entries of the second form are bounded by `a_j` on the annuli. -/
theorem ExteriorData.second_entries {T : Dispersive.Rays.TransportedDatum S}
    (E : ExteriorData P D hs Λ T) {j : ℕ} (hj : E.J ≤ j) {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space}
    (hx : x ∈ annulus j) : ‖secondEntries T t x‖ ≤ E.a j := by
  obtain ⟨θ⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have h := E.higher j hj t ht x hx plus θ
  have h₀ := Finset.single_le_sum (f := fun l => ‖ordered l (secondEntries T t) x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos 3))
  have h₁ : 0 ≤ ∑ l ∈ Finset.Icc 1 4, jet T plus θ t x l :=
    Finset.sum_nonneg fun l _ => jet_nonneg _ _ _ _ _ l
  have h₂ := curvatureLength_nonneg T t x
  have h₃ := curvatureGradient_nonneg T t x
  rw [ordered_zero] at h₀
  unfold jets at h
  linarith

namespace Geometry

variable (G : Geometry S d) (E : ExteriorData P D hs Λ G.transported)

/-- The adapted frame of a leaf. -/
private def triad {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (i : Fin 3) : Space :=
  (G.frameAt ht x).val i

private theorem length_triad {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    K (G.leaf_riemannian ht) (G.leafK t) x =
      arrayNorm fun q : Fin 3 × Fin 3 =>
        G.transported.slab.k (t,x) (G.triad ht x q.1) (G.triad ht x q.2) := by
  refine (G.K_eq ht x).trans (congrArg arrayNorm (funext fun q => ?_))
  exact (G.second_entry ht x q.1 q.2).symm

include E in
private theorem triad_le {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (i : Fin 3) :
    ‖G.triad ht x i‖ ≤ √Λ := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := (E.comparison t ht x (G.triad ht x i)).1
  have h₁ : G.transported.slab.h t x (G.triad ht x i) (G.triad ht x i) = 1 :=
    ((G.frameAt ht x).property i i).trans (if_pos rfl)
  rw [h₁,inv_mul_le_iff₀ (zero_lt_one.trans_le E.one_le),mul_one] at h
  exact h

include E in
/-- On the annuli the length of the second form is at most `3Λa_j`. -/
theorem second_annulus {j : ℕ} (hj : E.J ≤ j) {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space}
    (hx : x ∈ annulus j) : K (G.leaf_riemannian ht) (G.leafK t) x ≤ 3 * (Λ * E.a j) := by
  have hΛ := zero_le_one.trans E.one_le
  rw [G.length_triad ht x]
  refine (components_le (G.transported.slab.k (t,x)) _ hΛ (G.triad_le E ht x)).trans ?_
  have h : ‖entries (G.transported.slab.k (t,x))‖ ≤ E.a j := E.second_entries hj ht hx
  gcongr

include E in
/-- The second form of a slab with exterior data is bounded, in the leaf metrics. -/
theorem second_bounded : ∃ C : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 S) (x : ChartSpace),
    K (G.leaf_riemannian ht) (G.leafK t) x ≤ C := by
  obtain ⟨C,hC₀,hC⟩ := E.exists_bound
  have hc : IsCompact (Icc 0 S ×ˢ Metric.closedBall (0:ChartSpace) (2^E.J)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : ContinuousOn (fun z : ChartPoint => arrayNorm fun q : Fin 3 × Fin 3 =>
      G.kk q.1 q.2 z) (slab S) :=
    (continuousOn_finsetSum _ fun q _ => ((G.kk_smooth q.1 q.2).continuousOn.pow 2)).sqrt
  obtain ⟨B,hB⟩ := hc.bddAbove_image (hf.mono (prod_mono_right (subset_univ _)))
  refine ⟨max B (3 * (Λ * C)),fun t ht x => ?_⟩
  rcases le_total ‖x‖ (2^E.J) with hx | hx
  · rw [G.K_eq ht x]
    exact (hB ⟨(t,x),⟨ht,by simpa using hx⟩,rfl⟩).trans (le_max_left _ _)
  · obtain ⟨j,hj,hm⟩ := exists_annulus hx
    refine (G.second_annulus E hj ht hm).trans (le_max_of_le_right ?_)
    have hΛ := zero_le_one.trans E.one_le
    have h := hC j
    gcongr

end Geometry
end Curvature.Strategy.Provisional
