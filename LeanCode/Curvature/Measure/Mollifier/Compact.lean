import Curvature.Measure.Mollifier.Local
import Curvature.Sobolev.OpenTests
import Curvature.Green.Weak.Local

/-!
# Compact convergence of local mollifications

Lemma 16.4 (`st:fm016-1:local-mollification`). On a compact subset of
the open domain the kernels eventually see only a fixed compact
neighbourhood. Neither the function nor its derivatives need have
any integrability outside the domain.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Sobolev.Mollifier

open Green (LocalLp)

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Opens V} {K : Set V} {f g : V → E} {vs : List V} (ρ : Mollifier V)
    {α : Type*} {l : Filter α} {r : α → ℝ} {p : ℝ≥0∞}

theorem compact_ball (hK : K ⊆ Ω) (hk : IsCompact K) (hl : Tendsto r l (𝓝 0)) :
    ∀ᶠ i in l, ∀ x ∈ K, closedBall x (r i * ρ.radius) ⊆ Ω := by
  obtain ⟨d,hd,hc⟩ := hk.exists_cthickening_subset_open Ω.isOpen hK
  have ht : Tendsto (fun i => r i * ρ.radius) l (𝓝 0) := by simpa using hl.mul_const ρ.radius
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with i hi x hx
  exact (closedBall_subset_closedBall hi.le).trans ((closedBall_subset_cthickening hx d).trans hc)

theorem convolve_ae_eq {x : V} {δ : ℝ} (hd : 0 < δ)
    (hx : closedBall x (δ*ρ.radius) ⊆ Ω) (he : f =ᵐ[volume.restrict (Ω : Set V)] g) :
    ρ.convolve hd f x = ρ.convolve hd g x := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp he] with y hy
  by_cases hm : y ∈ closedBall x (δ*ρ.radius)
  · rw [hy (hx hm)]
  · have hz := image_eq_zero_of_notMem_tsupport
      (show y ∉ tsupport (fun z => (ρ.dilate hd).density (x-z)) from
        fun h => hm (ρ.kernel_support hd x h))
    simp [hz]

theorem local_convergence (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : LocalLp volume Ω p f) (hK : K ⊆ Ω) (hk : IsCompact K)
    (hr : ∀ i, 0 < r i) (hl : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (ρ.convolve (hr i) f - f) p (volume.restrict K)) l (𝓝 0) := by
  obtain ⟨d,hd,hc⟩ := hk.exists_cthickening_subset_open Ω.isOpen hK
  let L := cthickening d K
  have hL : IsCompact L := hk.cthickening
  have he := (memLp_indicator_iff_restrict hL.measurableSet).mpr (hf L hc hL)
  have ht : Tendsto (fun i => r i * ρ.radius) l (𝓝 0) := by simpa using hl.mul_const ρ.radius
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ρ.tendsto_convolve hp hpt he hr hl) (.of_forall fun _ => zero_le) ?_
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with i hi
  refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := K)))
  refine (eLpNorm_congr_ae ?_).le
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  have hs : closedBall x (r i*ρ.radius) ⊆ L :=
    (closedBall_subset_closedBall hi.le).trans (closedBall_subset_cthickening hx d)
  have hx' : x ∈ L := closedBall_subset_cthickening hx d (mem_closedBall_self hd.le)
  rw [Pi.sub_apply,Pi.sub_apply,indicator_of_mem hx']
  exact congrArg (· - f x) (ρ.convolve_congr (hr i) fun _ hy => (indicator_of_mem (hs hy) f).symm)

theorem uniform (hf : ContinuousOn f Ω) (hK : K ⊆ Ω) (hk : IsCompact K)
    (hr : ∀ i, 0 < r i) (hl : Tendsto r l (𝓝 0)) :
    TendstoUniformlyOn (fun i => ρ.convolve (hr i) f) f l K := by
  obtain ⟨d,hd,hc⟩ := hk.exists_cthickening_subset_open Ω.isOpen hK
  let L := cthickening d K
  have hL : IsCompact L := hk.cthickening
  have hu := hL.uniformContinuousOn_of_continuous (hf.mono hc)
  have ht : Tendsto (fun i => r i * ρ.radius) l (𝓝 0) := by simpa using hl.mul_const ρ.radius
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨a,ha,ha'⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [ht.eventually (gt_mem_nhds hd),ht.eventually (gt_mem_nhds ha)] with i hi hi'
  intro x hx
  have hs : closedBall x (r i*ρ.radius) ⊆ L :=
    (closedBall_subset_closedBall hi.le).trans (closedBall_subset_cthickening hx d)
  have hx' : x ∈ L := closedBall_subset_cthickening hx d (mem_closedBall_self hd.le)
  let m := ρ.dilate (hr i)
  have hm : Integrable (fun y => m.density (x-y)) volume :=
    (integrable_comp_sub_left m.density x).mpr m.integrable
  have hg := ρ.integrable_kernel (hr i) (hs.trans hc)
    (hf.locallyIntegrableOn Ω.isOpen.measurableSet)
  rw [dist_comm,dist_eq_norm]
  calc
    _ = ‖∫ y, m.density (x-y) • f y - m.density (x-y) • f x‖ := by
      rw [integral_sub hg (hm.smul_const _), integral_smul_const,integral_sub_left_eq_self,
        m.mass,one_smul]
      rfl
    _ ≤ ∫ y, m.density (x-y) * (ε/2) := by
      apply norm_integral_le_of_norm_le (hm.mul_const _)
      refine .of_forall fun y => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (m.nonneg _)]
      by_cases hy : y ∈ closedBall x (r i*ρ.radius)
      · exact mul_le_mul_of_nonneg_left (by
          rw [← dist_eq_norm]
          exact (ha' y (hs hy) x hx' ((mem_closedBall.mp hy).trans_lt hi')).le) (m.nonneg _)
      · have hz := image_eq_zero_of_notMem_tsupport
          (show y ∉ tsupport (fun z => (ρ.dilate (hr i)).density (x-z)) from
            fun h => hy (ρ.kernel_support (hr i) x h))
        change m.density (x-y) = 0 at hz
        rw [hz,zero_mul,zero_mul]
    _ < ε := by
      rw [integral_mul_const,integral_sub_left_eq_self,m.mass,one_mul]
      exact half_lt_self hε

theorem uniform_representative (hg : ContinuousOn g Ω)
    (he : f =ᵐ[volume.restrict (Ω : Set V)] g) (hK : K ⊆ Ω) (hk : IsCompact K)
    (hr : ∀ i, 0 < r i) (hl : Tendsto r l (𝓝 0)) :
    TendstoUniformlyOn (fun i => ρ.convolve (hr i) f) g l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ρ.uniform hg hK hk hr hl) ε hε,
    ρ.compact_ball hK hk hl] with i hi hs
  intro x hx
  rw [ρ.convolve_ae_eq (hr i) (hs x hx) he]
  exact hi x hx

end Curvature.Sobolev.Mollifier
