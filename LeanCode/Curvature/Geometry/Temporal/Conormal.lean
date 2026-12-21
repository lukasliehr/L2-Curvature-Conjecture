import Curvature.Geometry.Temporal.Basic
import Curvature.Geometry.Temporal.Orientation

/-!
# The conormal of a flattened time level

In Definition 137.2 the derivative of the first smooth coordinate is
nonzero on the full tangent space. It annihilates the tangent image of
the level. Raising it gives a nonzero multiple of the clock normal even
at a time face.

See `st:classical-assembly:setting`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

namespace Space
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

include h

theorem conormal_eq {s : J} (p : Leaf J t s)
    (α : TangentSpace I p.val →L[ℝ] ℝ)
    (hα : ∀ v, α (mfderiv S I (inclusion J t s) p v) = 0) :
    α = g p.val ((-α (normal I g t p.val)) • normal I g t p.val) := by
  let T := normal I g t p.val
  have ht : g p.val T T = -1 := h.slab.unit p.val
  ext v
  let w := v + g p.val T v • T
  have hw : g p.val T w = 0 := by
    rw [show w = v + g p.val T v • T from rfl, map_add,map_smul,smul_eq_mul,ht]
    ring
  have hker : mvfderiv I t p.val w = 0 := by
    unfold T normal at hw
    rw [map_smul (g p.val),smul_apply,smul_eq_mul,h.slab.metric.gradient_pairing] at hw
    exact (mul_eq_zero.mp hw).resolve_left (neg_ne_zero.mpr (h.slab.lapse_pos p.val).ne')
  have hr : w ∈ LinearMap.range (mfderiv S I (inclusion J t s) p).toLinearMap := by
    rw [h.slab.tangent_eq_ker]
    exact hker
  obtain ⟨u,hu⟩ := hr
  have he : α w = 0 := by rw [← hu]; exact hα u
  rw [map_smul (g p.val), smul_apply, smul_eq_mul]
  change α v = -α T * g p.val T v
  rw [show w = v + g p.val T v • T from rfl, map_add,map_smul,smul_eq_mul] at he
  linear_combination he

theorem level_conormal {s : J} {p q : Leaf J t s} (c : FlatChart I J t p.val)
    {a : M} (ha : q.val ∈ (extChartAt I a).source)
    {f : E → Model} {U : Set E} (ho : IsOpen U) (hm : extChartAt I a q.val ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ c.e.source ∧
      f (extChartAt I a z) = c.e z) :
    let α := (ContinuousLinearMap.fst ℝ ℝ X).comp (fderiv ℝ f (extChartAt I a q.val))
    let b := -α (chartD I a q.val (normal I g t q.val))
    b ≠ 0 ∧ α.comp (chartD I a q.val) = g q.val (b • normal I g t q.val) := by
  intro α b
  let j := inclusion J t s
  have hq := (he _ ha hm).1
  have hd : MDifferentiableAt S I j q := (h.slab.smooth s).mdifferentiable (by simp) q
  have hz : (Prod.fst : Model → ℝ) ∘ c.e ∘ j =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hq)] with x hx
    exact (c.level _ hx).mp (x.property.trans p.property.symm)
  have hc := hz.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ))
  have hl := (c.smooth hq).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) (Prod.fst : Model → ℝ) (c.e q.val) :=
    (ContinuousLinearMap.fst ℝ ℝ X).differentiableAt.mdifferentiableAt
  erw [mfderiv_comp (f := c.e ∘ j) q hL (hl.comp q hd), mfderiv_comp (f := j) q hl hd, c.derivative ha ho hm hf he,
    mfderiv_eq_fderiv, mfderiv_const] at hc
  have hf' : fderiv ℝ (Prod.fst : Model → ℝ) (c.e (j q)) = ContinuousLinearMap.fst ℝ ℝ X :=
    (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.fderiv
  erw [hf'] at hc
  have hB : α.comp (chartD I a q.val) = g q.val (b • normal I g t q.val) :=
    h.conormal_eq q _ (fun v => DFunLike.congr_fun hc v)
  refine ⟨?_,hB⟩
  intro hb
  obtain ⟨u,hu⟩ := (c.forward_invertible h.slab.dimension ha ho hm hf he).surjective (1,0)
  obtain ⟨v,hv⟩ := (chartD_invertible I ha).surjective u
  have hn := DFunLike.congr_fun hB v
  rw [hb,zero_smul,map_zero,zero_apply,ContinuousLinearMap.comp_apply,hv] at hn
  change (fderiv ℝ f _ u).1 = 0 at hn
  rw [hu] at hn
  exact one_ne_zero hn

end Space
end Curvature.Temporal
