import Curvature.Green.ProperComparison
import Curvature.Harmonic.Buffer
import Curvature.Harmonic.CompactBalls

/-!
# Compact caps for an upper-bounded end

For `st:fd205-1:caps` join each point of the bounded part of the end
to the fixed sphere along a radial segment. Its length is controlled
by the upper metric bound alone. The compact set removed to give the
original chart is allowed to be empty.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {s₀ s₁ s b : ℝ}

def endCap (χ : OpenPartialHomeomorph M X) (s : ℝ) : Set M := (endTail χ s)ᶜ

variable (hχ : χ ∈ maximalAtlas I ∞ M) (ht : χ.target = (exterior s₀ : Set X))
    (h₀ : 0 < s₀) (hs : s₀ < s)

omit [ChartedSpace X M] [IsManifold I ∞ M] in
theorem cap_mem {p : M} (hp : p ∈ χ.source) : p ∈ endCap χ s ↔ ‖χ p‖ ≤ s :=
  ⟨fun h => le_of_not_gt fun h' => h ⟨hp,h'⟩,fun h hh => h.not_gt hh.2⟩

include ht h₀ hs in
omit [ChartedSpace X M] [IsManifold I ∞ M] in
theorem cap_nonempty : (endCap χ s).Nonempty := by
  let x := EuclideanSpace.single (0:Fin 3) s
  have he : ‖x‖ = s := by simp [x,abs_of_pos (h₀.trans hs)]
  have hx : x ∈ χ.target := by rw [ht]; exact hs.trans_eq he.symm
  exact ⟨χ.symm x,(cap_mem (χ.map_target hx)).mpr (by rw [χ.right_inv hx,he])⟩

private theorem radial {x : X} (hx : 0 < ‖x‖) (h : ‖x‖ ≤ s) :
    ∃ v : X, ‖v‖ = s - ‖x‖ ∧ ‖x + v‖ = s ∧ ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ ‖x + t • v‖ := by
  let a := (s-‖x‖) / ‖x‖
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h) hx.le
  have hn : a * ‖x‖ = s-‖x‖ := div_mul_cancel₀ _ hx.ne'
  have hm (t : ℝ) : x + t • x = (1+t) • x := by rw [add_smul,one_smul]
  refine ⟨a • x,by rw [norm_smul,Real.norm_of_nonneg ha,hn],?_,?_⟩
  · rw [hm a,norm_smul,Real.norm_of_nonneg (by positivity),add_mul,hn]
    ring
  · intro t ht
    rw [smul_smul,hm (t*a),norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left hx.le (le_add_of_nonneg_right (by positivity))

variable [T2Space M] [ConnectedSpace M] (hg : IsRiemannian I g)
    (hb : 1 ≤ b) (hu : ∀ y ∈ χ.target, ∀ v, Atlas.coefficients χ g y v v ≤ b * ‖v‖ ^ 2)
include ht hχ h₀ hb hu

omit [T2Space M] in
theorem cap_to_sphere {p : M} (hp : p ∈ χ.source) (hc : p ∈ endCap χ s) :
    ∃ q ∈ χ.symm '' sphere (0:X) s, hg.dist p q ≤ Real.sqrt b * (s-s₀) := by
  have hx : s₀ < ‖χ p‖ := ht.le (χ.map_source hp)
  obtain ⟨v,hv,he,hm⟩ := radial (h₀.trans hx) ((cap_mem hp).mp hc)
  have he' := Harmonic.lifted_segment hg hχ (zero_le_one.trans hb) hu (χ p) v
    (fun t h => by rw [ht]; exact hx.trans_le (hm t h.1))
  rw [χ.left_inv hp] at he'
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top he'
  rw [ENNReal.toReal_ofReal (by positivity),hv] at hn
  exact ⟨_,⟨χ p + v,mem_sphere_zero_iff_norm.mpr he,rfl⟩,
    hn.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le _) (by positivity))⟩

include hs in
theorem cap_compact (hk : IsCompact χ.sourceᶜ) (hc : hg.LengthComplete) :
    IsCompact (endCap χ s) := by
  have hseq : hg.SequentiallyComplete := by
    intro u h
    apply hc
    intro ε hε
    obtain ⟨N,hn⟩ := h ε hε
    refine ⟨N,fun m hm n hn' => ?_⟩
    rw [← hg.ofReal_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (hn m hm n hn')
  obtain ⟨p,hp⟩ := cap_nonempty ht h₀ hs
  have hsph : sphere (0:X) s ⊆ χ.target := by
    rw [ht]
    exact fun _ hx => hs.trans_eq (mem_sphere_zero_iff_norm.mp hx).symm
  have hK := hk.union ((isCompact_sphere _ _).image_of_continuousOn (χ.continuousOn_symm.mono hsph))
  letI : MetricSpace M := hg.metric
  have hd : Continuous (hg.dist p) := (hg.lipschitz_dist p).continuous
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hh (q) (hq : q ∈ χ.sourceᶜ ∪ χ.symm '' sphere (0:X) s) : hg.dist p q ≤ D :=
    (le_abs_self _).trans (hD q hq)
  refine (hg.compact_closedBall hseq p (D + Real.sqrt b * (s-s₀))).of_isClosed_subset
    (endTail_open χ s).isClosed_compl ?_
  intro z hz
  change hg.dist p z ≤ _
  by_cases hu' : z ∈ χ.source
  · obtain ⟨q,hq,hl⟩ := cap_to_sphere hχ ht h₀ hg hb hu hu' hz
    rw [hg.dist_symm] at hl
    exact (hg.dist_triangle_le p q z).trans (add_le_add (hh q (.inr hq)) hl)
  exact (hh z (.inl hu')).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.le)))

end Curvature.Green
