import Curvature.Harmonic.ComposeCutoff.Uniform
import Curvature.Calculus.Principal

/-!
# Chain terms on a compactly contained domain

`st:fd019-2:compose-cutoff`. Ordered partitions record the directions
in each factor. At order three the one-block term contains the whole
third derivative of the inner function. Every other block has size at
most two, so all those factors converge uniformly.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Mixed
open Weighted (StringIndex)
open Calculus (chainTerm composition_formula chain_split properPartitions partSize_lt)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set X} {f : ℕ → X → E} {u : X → E} {φ : E → F} {m : ℕ}

private def block (φ : E → F) (σ : StringIndex m) (π : OrderedFinpartition m)
    (u : X → E) (x : X) :=
  iteratedFDeriv ℝ π.length φ (u x) (fun i => slot (σ ∘ π.emb i) u x)

private theorem comp_slot {x : X} (hu : ContDiffAt ℝ ∞ u x) (hφ : ContDiff ℝ ∞ φ)
    (σ : StringIndex m) :
    slot σ (φ ∘ u) x = ∑ π : OrderedFinpartition m, block φ σ π u x := by
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  exact composition_formula ((hφ.of_le hm).contDiffAt) (hu.of_le hm)
    (fun i => Sobolev.axis (σ i))

private theorem comp_slot_split {x : X} (hu : ContDiffAt ℝ ∞ u x) (hφ : ContDiff ℝ ∞ φ)
    (hm : 0 < m) (σ : StringIndex m) :
    slot σ (φ ∘ u) x = fderiv ℝ φ (u x) (slot σ u x) +
      ∑ π ∈ properPartitions m, block φ σ π u x := by
  have hk := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [slot, chain_split hm ((hφ.of_le hk).contDiffAt) (hu.of_le hk),
    _root_.add_apply, _root_.sum_apply]
  rfl

variable (h : Mixed O f u) (ho : IsOpen O) (hk : IsCompact (closure O))
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O)
    (hu : ∀ x ∈ closure O, ContDiffAt ℝ ∞ u x) (hφ : ContDiff ℝ ∞ φ)

include h ho hf hu in
private theorem uniform_value : TendstoUniformlyOn f u atTop O := by
  have hs : ContDiffOn ℝ ∞ u O :=
    fun x hx => (hu x (subset_closure hx)).contDiffWithinAt
  simpa only [slot_zero] using h.uniform_slot ho hf hs (Nat.zero_le 2) Fin.elim0

include h ho hk hf hu hφ

private theorem uniform_block (σ : StringIndex m) (π : OrderedFinpartition m)
    (hm : ∀ i, π.partSize i ≤ 2) :
    TendstoUniformlyOn (fun n => block φ σ π (f n)) (block φ σ π u) atTop O := by
  let V (v : X → E) (x : X) (i : Fin π.length) := slot (σ ∘ π.emb i) v x
  have hc : ContinuousOn u (closure O) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hs : ContDiffOn ℝ ∞ u O := fun x hx => (hu x (subset_closure hx)).contDiffWithinAt
  have ht : TendstoUniformlyOn (fun n => V (f n)) (V u) atTop O :=
    uniform_family fun i => h.uniform_slot ho hf hs (hm i) _
  have hv : ContinuousOn (V u) (closure O) := continuousOn_pi.mpr fun i x hx =>
    (slot_continuousAt (hu x hx) (σ ∘ π.emb i)).continuousWithinAt
  have hd := hφ.continuous_iteratedFDeriv
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl π.length)
  let Φ := fun p : E × (Fin π.length → E) => iteratedFDeriv ℝ π.length φ p.1 p.2
  have hΦ : Continuous Φ := (hd.comp continuous_fst).eval continuous_snd
  exact postcomp hk (hc.prodMk hv) (uniform_pair (uniform_value h ho hf hu) ht) hΦ

theorem uniform_comp_slot (hm : m ≤ 2) (σ : StringIndex m) :
    TendstoUniformlyOn (fun n => slot σ (φ ∘ f n)) (slot σ (φ ∘ u)) atTop O := by
  have hb := uniform_sum (f := fun π n => block φ σ π (f n))
    (u := fun π => block φ σ π u) Finset.univ
    (fun π _ => uniform_block h ho hk hf hu hφ σ π fun i => (π.partSize_le i).trans hm)
  refine (hb.congr_right (fun x hx =>
    (comp_slot (hu x (subset_closure hx)) hφ σ).symm)).congr ?_
  filter_upwards [hf] with n hn x hx
  exact (comp_slot (hn.contDiffAt (ho.mem_nhds hx)) hφ σ).symm

private theorem uniform_remainder (hm : m ≤ 3) (hm' : 0 < m) (σ : StringIndex m) :
    TendstoUniformlyOn (fun n x => slot σ (φ ∘ f n) x -
      fderiv ℝ φ (f n x) ((slot σ (f n) - slot σ u) x)) (slot σ (φ ∘ u)) atTop O := by
  have hb := uniform_sum (f := fun π n => block φ σ π (f n))
    (u := fun π => block φ σ π u) (properPartitions m)
    (fun π hπ => uniform_block h ho hk hf hu hφ σ π fun i => by
      have := partSize_lt hπ i
      omega)
  have hc : ContinuousOn u (closure O) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (slot σ u) (closure O) :=
    fun x hx => (slot_continuousAt (hu x hx) σ).continuousWithinAt
  have ht : TendstoUniformlyOn (fun _ : ℕ => slot σ u) (slot σ u) atTop O :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => .of_forall fun _ _ _ => by simpa
  let Φ := fun p : E × E => fderiv ℝ φ p.1 p.2
  have hΦ : Continuous Φ :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have hA := postcomp hk (hc.prodMk hd) (uniform_pair (uniform_value h ho hf hu) ht) hΦ
  refine ((hA.add hb).congr_right (fun x hx =>
    (comp_slot_split (hu x (subset_closure hx)) hφ hm' σ).symm)).congr ?_
  filter_upwards [hf] with n hn x hx
  simp only [Pi.add_apply, Function.comp_apply, Φ]
  rw [comp_slot_split (hn.contDiffAt (ho.mem_nhds hx)) hφ hm' σ, Pi.sub_apply, map_sub]
  abel

theorem two_comp_slot (hm : m ≤ 3) (σ : StringIndex m) :
    Tendsto (fun n => eLpNorm (slot σ (φ ∘ f n) - slot σ (φ ∘ u)) 2
      (volume.restrict O)) atTop (𝓝 0) := by
  by_cases hm' : m ≤ 2
  · exact uniform_two ho hk (uniform_comp_slot h ho hk hf hu hφ hm' σ)
  have hc : ContinuousOn u (closure O) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hs : ContDiffOn ℝ ∞ u O := fun x hx => (hu x (subset_closure hx)).contDiffWithinAt
  have hd := hφ.continuous_fderiv (by simp)
  have hA := postcomp hk hc (uniform_value h ho hf hu) hd
  refine two_of_leading ho hk hA (hd.comp_continuousOn hc) (h.two_slot ho hf hs hm σ)
    ?_ (slot_continuous ho (hφ.comp_contDiffOn hs) σ)
    (uniform_remainder h ho hk hf hu hφ hm (by omega) σ)
  filter_upwards [hf] with n hn
  exact ⟨hd.comp_continuousOn hn.continuousOn,
    (slot_continuous ho hn σ).sub (slot_continuous ho hs σ),
    slot_continuous ho (hφ.comp_contDiffOn hn) σ⟩

end Curvature.Harmonic.Mixed
