import Curvature.Elliptic.DifferenceQuotient.Glue
import Curvature.Analysis.Partition

/-!
# Uniform ellipticity and cutoffs for each compact subset

The last step of `st:cz-b:difference-quotient` allows the constants
to depend on the chosen compact neighbourhood.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d}

theorem compact_ellipticity (hK : IsCompact K) (hq : ContinuousOn q K)
    (hp : ∀ x ∈ K, (q x).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x ∈ K, ∀ v : Domain d,
      a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (q x) v,v⟫ ∧
        ⟪euclideanOperator (q x) v,v⟫ ≤ b * ‖v‖ ^ 2 := by
  let S := K ×ˢ sphere (0 : Domain d) 1
  let F := fun p : Domain d × Domain d => ⟪matrixAction d (q p.1) p.2,p.2⟫
  have hc : IsCompact S := hK.prod (isCompact_sphere _ _)
  have he : ContinuousOn F S :=
    (((matrixAction d).continuous.comp_continuousOn
      (hq.comp continuous_fst.continuousOn (fun _ hx => hx.1))).clm_apply
        continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hpos (p) (hp' : p ∈ S) : 0 < F p := by
    have hu : p.2 ≠ 0 := by
      have hh := hp'.2
      rw [mem_sphere,dist_zero_right] at hh
      exact norm_ne_zero_iff.mp (by rw [hh]; norm_num)
    have hv : p.2.ofLp ≠ 0 := fun h => hu (congrArg (WithLp.toLp 2) h)
    have hi := (hp _ hp'.1).dotProduct_mulVec_pos hv
    rw [star_trivial, matrix_form_inner,real_inner_comm] at hi
    exact hi
  have hs : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ p ∈ S, a ≤ F p ∧ F p ≤ b := by
    rcases S.eq_empty_or_nonempty with hem|hn
    · exact ⟨1,1,one_pos,le_rfl,by simp [hem]⟩
    obtain ⟨p,hp',h₁⟩ := hc.exists_isMinOn hn he
    obtain ⟨r,hr,h₂⟩ := hc.exists_isMaxOn hn he
    exact ⟨F p,F r,hpos _ hp',h₁ hr,fun _ hz => ⟨h₁ hz,h₂ hz⟩⟩
  obtain ⟨a,b,ha,hab,h⟩ := hs
  refine ⟨a,b,ha,hab,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ sphere (0 : Domain d) 1 := by
    simp [w,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have heq : ⟪euclideanOperator (q x) v,v⟫ = F (x,w) * ‖v‖ ^ 2 := by
    change _ = ⟪euclideanOperator (q x) w,w⟫ * ‖v‖ ^ 2
    unfold w
    rw [map_smul,real_inner_smul_left, real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hv]
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (h (x,w) ⟨hx,hw⟩).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right (h (x,w) ⟨hx,hw⟩).2 (sq_nonneg _)⟩

private theorem derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain d → E} (hA : IsCompact A) (hs : A ⊆ Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ A, ∀ v, ‖fderiv ℝ f x v‖ ≤ L * ‖v‖ := by
  obtain ⟨L,hL⟩ := hA.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).mono hs)
  exact ⟨max 0 L,le_max_left _ _,fun x hx v =>
    (fderiv ℝ f x).le_of_opNorm_le ((hL x hx).trans (le_max_right _ _)) v⟩

theorem compact_bounds (hK : IsCompact K) (hs : K ⊆ Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef) :
    ∃ (η : Domain d → ℝ) (δ a b L M : ℝ), ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      K ⊆ plateau η ∧ 0 < δ ∧ cthickening δ (tsupport η) ⊆ Ω ∧
      (∀ z ∈ cthickening δ (tsupport η), ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖) ∧
      Bounds q η (tsupport η) a b L M := by
  obtain ⟨η,hη,hr,hc,hu,⟨W,hw,hkw,hone⟩,-⟩ := euclidean_cutoff hK Ω.isOpen hs
  obtain ⟨δ,hδ,hd⟩ := hc.exists_cthickening_subset_open Ω.isOpen hu
  obtain ⟨a,b,ha,hab,he⟩ := compact_ellipticity hc (hq.continuousOn.mono hu) (fun x hx => hp x (hu hx))
  obtain ⟨L,hL,hb⟩ := derivative_bound hc.cthickening hd hq
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (gradient_smooth hη).continuous.continuousOn
  have hk : K ⊆ plateau η := hkw.trans (interior_maximal (show W ⊆ {x | η x = 1}
    from fun _ hx => hone _ hx) hw)
  refine ⟨η,δ,a,b,L,max 0 M,hη,hc,hk,hδ,hd,hb,ha,hab,hL,le_max_left _ _,?_,he,?_,Subset.rfl,
    fun x _ => hr x,fun x hx => (hM x hx).trans (le_max_right _ _)⟩
  · exact fun x hx => Matrix.isHermitian_iff_isSymm.mp (hp x (hu hx)).isHermitian
  · exact fun x hx => hb x (closedBall_subset_cthickening hx _ (mem_closedBall_self hδ.le))

end Curvature.Elliptic.DifferenceQuotient
