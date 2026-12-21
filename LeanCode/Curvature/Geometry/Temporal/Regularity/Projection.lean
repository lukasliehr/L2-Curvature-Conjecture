import Curvature.Geometry.Temporal.Regularity.Metric

/-!
# Recovering the normal from the spatial projection

For `st:fd010-1:normal-regularity`, the ambient test vector has
constant components in the chosen chart. Subtract its tangential
projection using the inverse pullback form. The remainder is a
positive multiple of the normal wherever the test vector increases
the clock. Normalization there needs no time derivative of the clock
gradient.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal

open Harmonic (X)
open Parameter (OnBoxes Regular)
open Chart (Form)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

/-- The normal component after subtracting the orthogonal projection
onto the columns of the spatial differential. -/
def perp (B : Form E) (D : X →L[ℝ] E) (G : Form X) (W : E) : E :=
  W - D (G.inverse ((B W).comp D))

private theorem perp_eq {B : Form E} {D : X →L[ℝ] E} {G : Form X} {W T : E} {b : ℝ}
    (hi : G.IsInvertible) (hg : ∀ u v, B (D u) (D v) = G u v)
    (ht : ∀ v, B T (D v) = 0) (hw : ∃ u, D u = W - b • T) :
    perp B D G W = b • T := by
  obtain ⟨u,hu⟩ := hw
  have he : G u = (B W).comp D := by
    ext v
    rw [← hg,hu,map_sub (B),map_smul (B),sub_apply,smul_apply,ht,smul_zero,sub_zero]
    rfl
  rw [perp,← he,hi.inverse_apply_self,hu,sub_sub_cancel]

private theorem normalize {B : Form E} {Q T : E} {b : ℝ}
    (ht : B T T = -1) (hq : Q = b • T) (hb : 0 < b) :
    0 < -B Q Q ∧ T = (Real.sqrt (-B Q Q))⁻¹ • Q := by
  have he : -B Q Q = b^2 := by
    rw [hq,map_smul (B),smul_apply,map_smul,ht,smul_eq_mul,smul_eq_mul]
    ring
  rw [he, Real.sqrt_sq hb.le,hq,inv_smul_smul₀ hb.ne']
  exact ⟨sq_pos_of_pos hb,rfl⟩

namespace Parametrization

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}

include P h

theorem projection (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    (W : E) (hw : 0 < mvfderiv I t (inLabels F χ z) ((chartD I a (inLabels F χ z)).inverse W)) :
    let p := inLabels F χ z
    let B := chartMetric I g a (extChartAt I a p)
    let G := Atlas.coefficients χ (P.metric z.1) z.2
    let Q := perp B (labelD I F χ a z) G W
    0 < -B Q Q ∧ chartD I a p (normal I g t p) = (Real.sqrt (-B Q Q))⁻¹ • Q := by
  intro p B G Q
  let T := normal I g t p
  let w := (chartD I a p).inverse W
  let b := -g p T w
  have hb : 0 < b := by
    change 0 < -g p (normal I g t p) w
    rw [normal,map_smul (g p),smul_apply,h.slab.metric.toSmoothMetric.gradient_pairing,
      smul_eq_mul,neg_mul,neg_neg]
    exact mul_pos (h.slab.lapse_pos _) hw
  have hk : mvfderiv I t p (w - b • T) = 0 := by
    have hu : g p T T = -1 := h.slab.unit p
    have ho : g p T (w - b • T) = 0 := by
      rw [map_sub,map_smul,hu,smul_eq_mul]
      unfold b
      ring
    change g p (normal I g t p) (w - b • T) = 0 at ho
    rw [normal,map_smul (g p),smul_apply,h.slab.metric.toSmoothMetric.gradient_pairing,
      smul_eq_mul] at ho
    exact (mul_eq_zero.mp ho).resolve_left (neg_ne_zero.mpr (h.slab.lapse_pos p).ne')
  have hu : B (chartD I a p T) (chartD I a p T) = -1 :=
    (chartMetric_map I g hz.2 T T).trans (h.slab.unit p)
  refine normalize hu (perp_eq (P.label_metric_invertible h hχ hz.1) (P.label_metric hχ hz)
    (P.label_orthogonal h hχ hz) ?_) hb
  obtain ⟨u,hu'⟩ := P.label_surj h hχ hz (w - b • T) hk
  refine ⟨u,hu'.trans ?_⟩
  change chartD I a p (w - b • T) = _
  rw [map_sub,map_smul,show chartD I a p w = W from
    (chartD_invertible I hz.2).self_apply_inverse _]

theorem normal_regular (hχ : χ ∈ maximalAtlas S ∞ N) (a : M) :
    OnBoxes (region I J F χ a)
      (fun z => chartD I a (inLabels F χ z) (normal I g t (inLabels F χ z))) := by
  apply Parameter.OnBoxes.of_local
  intro z hz
  let p := inLabels F χ z
  let W := chartD I a p (normal I g t p)
  let r := fun y => mvfderiv I t (inLabels F χ y) ((chartD I a (inLabels F χ y)).inverse W)
  have hc : ContinuousOn r (region I J F χ a) :=
    (h.slab.constant_field_dt a W).comp
      ((P.inLabels_continuous χ).mono inter_subset_left) inter_subset_right
  have hp : 0 < r z := by
    change 0 < mvfderiv I t p ((chartD I a p).inverse (chartD I a p (normal I g t p)))
    rw [(chartD_invertible I (show p ∈ (extChartAt I a).source from hz.2)).inverse_apply_self]
    exact h.slab.normal_dt_pos p
  refine ⟨region I J F χ a ∩ r ⁻¹' Ioi 0,inter_mem self_mem_nhdsWithin
    ((hc z hz).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hp)),?_⟩
  intro K V hK hn hv hs
  have hr := hs.trans inter_subset_left
  have hD := P.labelD_regular hχ a K V hK hn hv hr
  have hB := P.ambient_metric_regular h hχ a K V hK hn hv hr
  have hG := P.form_regular h hχ K V hK hn hv (hr.trans inter_subset_left)
  have hi := hG.inverse fun _ hy => P.label_metric_invertible h hχ (hr hy).1
  have hW := hD.const W
  have hQ := hW.sub (hD.clm_apply (hi.clm_apply ((hB.clm_apply hW).clm_comp hD)))
  have hb := ((hB.clm_apply hQ).clm_apply hQ).neg
  have hq (y : Model) (hy : y ∈ K ×ˢ V) := P.projection h hχ (hr hy) W (hs hy).2
  exact ((hb.invSqrt (fun y hy => (hq y hy).1)).smul hQ).congr fun y hy => (hq y hy).2

end Parametrization
end Curvature.Temporal
