import Curvature.Restart.EndAtlas.Square
import Curvature.Restart.WeightedData.Continuity.Classes
import Curvature.ClassicalLapse.NormalFields.Regular

/-!
# Continuity of the weighted norms on a compact shell

Each spatial derivative of a jointly smooth field is jointly
continuous on the compact shell, also at the two time faces.
Continuity of integration on compact sections gives convergence
of the squared differences. The exterior comparison takes care of
the remaining noncompact region.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.EndAtlas
open Harmonic (X metricMatrix)
open Weighted (exterior vol)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

namespace Shell
open Weighted (MemWeighted Hs weightedNorm weight exponent Index JetIndex)
open Sobolev (axis)
open Extension.Classical (classicalPartial)
open Exterior.Continuity (outer shell shell_compact)
open Initial (endSquare)

variable {m : ℕ} {δ r : ℝ} {a : X → EndChart.Array} {f g : ℝ → X → Mat}
    {T : Set ℝ} {s : ℝ}

def Regular (T : Set ℝ) (r : ℝ) (f : ℝ → X → Mat) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2 i j)
    (T ×ˢ (exterior r : Set X))

private def assemble : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem Regular.spatial (hr : Regular T r f) (hs : s ∈ T) :
    ContDiffOn ℝ ∞ (f s) (exterior r) := by
  have hh : ContDiffOn ℝ ∞ (fun x => fun i j => f s x i j) (exterior r) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (hr i j).comp (f := fun x => (s,x)) (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hx => ⟨hs,hx⟩)
  exact assemble.contDiff.comp_contDiffOn hh

theorem Regular.difference (h : Regular T r f) (hs : s ∈ T) :
    Regular T r (fun t => f t - f s) :=
  fun i j => (h i j).sub ((h i j).comp (f := fun z : ℝ × X => (s,z.2))
    (contDiffOn_const.prodMk contDiffOn_snd) (fun _ hz => ⟨hs,hz.2⟩))

theorem Regular.kernel (h : Regular T (1/2) g) (ht : UniqueDiffOn ℝ T)
    (r δ : ℝ) (α : Index) :
    ContinuousOn (Function.uncurry (fun t => Shell.kernel δ α (g t)))
      (T ×ˢ shell 1 (r+1+1)) := by
  have hsub : T ×ˢ shell 1 (r+1+1) ⊆ T ×ˢ (exterior (1/2) : Set X) :=
    fun _ hx => ⟨hx.1,(by norm_num : (1/2:ℝ) < 1).trans_le hx.2.1⟩
  have hw : Continuous (fun x => weight x ^ (2 * exponent δ α)) :=
    (Weighted.weight_smooth.rpow_const_of_ne fun x => (Weighted.weight_pos x).ne').continuous
  have hd (i j : Fin 3) : ContinuousOn
      (fun z : ℝ × X => classicalPartial α (fun y => g z.1 y i j) z.2)
      (T ×ˢ shell 1 (r+1+1)) :=
    (ClassicalLapse.directional_joint ht (exterior (1/2)).isOpen
      (f := fun t x => g t x i j) (h i j) _).continuousOn.mono hsub
  exact (hw.comp continuous_snd).continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hd i j).abs.pow 2)

theorem local_finite (h : Regular T (1/2) g) (ht : UniqueDiffOn ℝ T)
    (hs : s ∈ T) (r : ℝ) (m : ℕ) (δ : ℝ) : localSq r m δ (g s) < ⊤ := by
  unfold localSq
  refine ENNReal.sum_lt_top.mpr fun α _ => ?_
  have hi := integrableOn_compact_section (μ := volume)
    (shell_compact 1 (r+1+1)) (h.kernel ht r δ α.val) hs
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => nonneg _ _ _ x)]
  exact ENNReal.ofReal_lt_top

theorem local_limit (h : Regular T (1/2) g) (ht : UniqueDiffOn ℝ T)
    (hs : s ∈ T) (r : ℝ) (m : ℕ) (δ : ℝ) :
    Tendsto (fun u => localSq r m δ (g u - g s)) (𝓝[T] s) (𝓝 0) := by
  have hl (α : JetIndex m) : Tendsto (fun u => ∫⁻ x in shell 1 (r+1+1),
      ENNReal.ofReal (kernel δ α.val (g u - g s) x)) (𝓝[T] s) (𝓝 0) :=
    Exterior.Continuity.shell_limit hs ((h.difference hs).kernel ht r δ α.val)
      (fun _ _ x _ => nonneg _ _ _ x) (fun x _ => zero _ _ _ x)
  simpa only [localSq,Finset.sum_const_zero] using!
    tendsto_finsetSum (a := fun _ : JetIndex m => (0:ℝ≥0∞)) Finset.univ (fun α _ => hl α)

variable {A : ↥(univ : Set T) → X → EndChart.Array}

/-- A common inner chart can also be used for array-valued fields
that are only continuous in the full weighted norm at infinity. -/
theorem patch (ht : UniqueDiffOn ℝ T) (hf : Regular T r f)
    (hg : Regular T (1/2) g)
    (he : ∀ s ∈ T, EqOn (g s) (f s) (exterior (r+1+1)))
    (ha : ∀ s : ↥(univ : Set T), ∀ x ∈ exterior 1, ∀ i j,
      A s x (i,j) = g s.val.val x i j)
    (hm : ∀ t : T, MemWeighted (exterior r) m δ (f t.val))
    (hc : Continuous (fun t : T => (hm t).toHs ℝ)) :
    (∀ s, endSquare m δ (A s) < ⊤) ∧
    ∀ s, Tendsto (fun t => endSquare m δ (A t - A s)) (𝓝 s) (𝓝 0) := by
  constructor
  · intro s
    exact (compare m δ (ha s) (he _ s.val.property) (hf.spatial s.val.property)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨local_finite hg ht s.val.property r m δ,
        ENNReal.pow_lt_top (hm s.val).2⟩)
  · intro s
    have hu : Tendsto (fun t : ↥(univ : Set T) => t.val.val) (𝓝 s) (𝓝[T] s.val.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtype_val.comp continuous_subtype_val).tendsto s,
        Eventually.of_forall fun t => t.val.property⟩
    have h₁ := (local_limit hg ht s.val.property r m δ).comp hu
    have h₂ : Tendsto (fun t : ↥(univ : Set T) =>
        weightedNorm (exterior r) m δ (f t.val.val - f s.val.val) ^ 2) (𝓝 s) (𝓝 0) := by
      simp_rw [← fun t : ↥(univ : Set T) => Exterior.Continuity.dist_sq (hm t.val) (hm s.val)]
      have hh := (hc.comp continuous_subtype_val).tendsto s
      simpa only [Function.comp_apply,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),
        ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal
          ((hh.dist (tendsto_const_nhds (x := (hm s.val).toHs ℝ))).pow 2)
    have h₃ := h₁.add h₂
    rw [add_zero] at h₃
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃
      (fun _ => zero_le) fun t => ?_
    apply compare m δ (g := g t.val.val - g s.val.val)
    · intro x hx i j
      change A t x (i,j) - A s x (i,j) = g t.val.val x i j - g s.val.val x i j
      rw [ha t x hx,ha s x hx]
    · intro x hx
      rw [Pi.sub_apply,Pi.sub_apply,he _ t.val.property hx,he _ s.val.property hx]
    · exact (hf.spatial t.val.property).sub (hf.spatial s.val.property)

end Shell
end Curvature.Restart.EndAtlas
