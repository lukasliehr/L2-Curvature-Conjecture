import Curvature.Introduction.Development.VolumeUpper
import Curvature.Harmonic.CompactBalls

/-!
# Real volume ratios on compact sets of centres

For `st:fd208-1:core-balls`, completeness gives finite volume on
every finite ball. At each point translate a fixed nearby chart to
all centres in a smaller ball. A single positive constant then works
on any compact set of centres, including the empty set.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.volumeRadius
open Harmonic (X volumeMeasure)
open Atlas

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {χ : OpenPartialHomeomorph M X} {x : M}

private theorem translate (hχ : χ ∈ maximalAtlas I ∞ M) (hx : x ∈ χ.source) (g : BilinearField I M) :
    ∃ ψ : OpenPartialHomeomorph M X, ψ ∈ maximalAtlas I ∞ M ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      ∀ y, y + χ x ∈ χ.target → y ∈ ψ.target ∧
        coefficients ψ g y = coefficients χ g (y + χ x) := by
  let ψ := χ.trans (Homeomorph.subRight (χ x)).toOpenPartialHomeomorph
  have ha : ψ ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    constructor
    · have hs : ψ.source ⊆ χ.source := fun _ h => h.1
      exact ((contMDiffOn_of_mem_maximalAtlas hχ).mono hs).sub_const (χ x)
    · have ht : ContMDiff I I ∞ (fun y => y + χ x) := contMDiff_iff_contDiff.mpr (by fun_prop)
      exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp ht.contMDiffOn (fun _ hy => hy.2)
  refine ⟨ψ,ha,⟨hx,mem_univ _⟩,sub_self _,fun y hy => ?_⟩
  have hm : y ∈ ψ.target := ⟨mem_univ _,hy⟩
  refine ⟨hm,?_⟩
  obtain ⟨p,hp,rfl⟩ := ψ.surjOn hm
  have h : χ ∘ ψ.symm =ᶠ[𝓝 (ψ p)] fun z => z + χ x := by
    filter_upwards [ψ.open_target.mem_nhds hm] with z hz using χ.right_inv hz.2
  have hd : fderiv ℝ (χ ∘ ψ.symm) (ψ p) = ContinuousLinearMap.id ℝ X := by
    rw [h.fderiv_eq]
    exact ((hasFDerivAt_id (𝕜 := ℝ) _).add_const (χ x)).fderiv
  ext u v
  rw [coefficients_transition ha hp hχ hp.1,hd,show ψ p = χ p - χ x from rfl,sub_add_cancel]
  rfl

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {r m A d : ℝ} (hc : hg.LengthComplete)

def ballRatio (x : M) (r : ℝ) : ℝ :=
  (volumeMeasure hg (hg.spatialBall x r)).toReal / r^3

include hc

theorem finite_ball (x : M) {r : ℝ} (hr : 0 ≤ r) :
    volumeMeasure hg (hg.spatialBall x r) < ⊤ :=
  (measure_mono (show hg.spatialBall x r ⊆ {y | hg.edist x y ≤ ENNReal.ofReal r} from
    fun y hy => (show hg.edist x y < ENNReal.ofReal r from hy).le)).trans_lt
      ((hg.volumeMeasure_properties b₀).2.1 _ (hg.compact_length_ball hc x hr))

theorem ratio_iff (x : M) (hr : 0 < r) (a : ℝ) :
    a ≤ ballRatio hg x r ↔ ENNReal.ofReal (a * r^3) ≤ volumeMeasure hg (hg.spatialBall x r) := by
  rw [ballRatio,le_div_iff₀ (pow_pos hr _),ENNReal.ofReal_le_iff_le_toReal
    (finite_ball hg hc x hr.le).ne]

theorem real_le_iff [Nonempty M] {a : ℝ} (ha : 0 ≤ a) :
    a ≤ (volumeRadius hg 1).toReal ↔ ∀ x : M, ∀ r ∈ Ioc (0:ℝ) 1, a ≤ ballRatio hg x r := by
  rw [← ENNReal.ofReal_le_iff_le_toReal (upper hg).2.1.ne,ofReal_le_iff hg ha]
  exact forall_congr' fun x => forall_congr' fun r => forall_congr' fun hr =>
    (ratio_iff hg hc x hr.1 a).symm

/-- Translation permits using the same chart for all centres whose
coordinate d-ball lies in the region of comparison. -/
theorem translated_lower (hχ : χ ∈ maximalAtlas I ∞ M) (hx : x ∈ χ.source)
    (hd : 0 < d) (hm : 0 < m) (hmA : m ≤ A)
    (hh : ∀ y ∈ closedBall (0:X) d, y + χ x ∈ χ.target ∧
      ∀ v, m^2 * ‖v‖^2 ≤ coefficients χ g (y + χ x) v v ∧
        coefficients χ g (y + χ x) v v ≤ A^2 * ‖v‖^2)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    (m/A)^3 * (4*π/3) * min 1 (m*d) ^ 3 ≤ ballRatio hg x r := by
  obtain ⟨ψ,hψ,hp,h₀,he⟩ := translate hχ hx g
  apply (ratio_iff hg hc x hr.1 _).mpr
  refine hg.centered_unit_lower hψ hp h₀ hd
    (fun y hy => (he y (hh y hy).1).1) hm hmA ?_ hr.1 hr.2
  intro y hy v
  have hv := hh y (ball_subset_closedBall hy)
  rw [(he y hv.1).2]
  exact hv.2 v

theorem compact_lower {C : Set M} (hC : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, ∀ r ∈ Ioc (0:ℝ) 1, c ≤ ballRatio hg x r := by
  refine hC.induction_on (p := fun W => ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ W, ∀ r ∈ Ioc (0:ℝ) 1, c ≤ ballRatio hg x r)
    ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro U V huv ⟨b,hb,h⟩
    exact ⟨b,hb,fun x hx => h x (huv hx)⟩
  · rintro U V ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
    refine ⟨min a b,lt_min ha hb,fun x hx r hr => ?_⟩
    rcases hx with hx|hx
    · exact (min_le_left _ _).trans (hu x hx r hr)
    · exact (min_le_right _ _).trans (hv x hx r hr)
  intro x _
  obtain ⟨ψ,hψ,hx,h₀,R,hR,ht,hh⟩ :=
    small_chart hg x (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let W := ψ.source ∩ ψ ⁻¹' Metric.ball 0 (R/2)
  have hw : W ∈ 𝓝 x := (ψ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    ⟨hx,by rw [mem_preimage,h₀]; exact mem_ball_self (half_pos hR)⟩
  have hm : (0:ℝ) < 1-1/2 := by norm_num
  refine ⟨W,mem_nhdsWithin_of_mem_nhds hw,((1-1/2)/(1+1/2))^3 * (4*π/3) *
    min 1 ((1-1/2)*(R/2)) ^ 3,by positivity,fun p hp r hr =>
    translated_lower hg hc hψ hp.1 (half_pos hR) hm (by norm_num) ?_ hr⟩
  intro y hy
  have hy' : y + ψ p ∈ Metric.ball 0 R := by
    have hu := mem_closedBall_zero_iff.mp hy
    have hv := mem_ball_zero_iff.mp hp.2
    exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
  exact ⟨ht (ball_subset_closedBall hy'),hh _ hy'⟩

end Curvature.volumeRadius
