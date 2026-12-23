import Curvature.Optical.Planar.LeafSlices.Approximation
import Curvature.Optical.Planar.LeafSlices.Coordinates
import Curvature.Optical.Planar.LeafSlices.Graph

/-!
# Identification on one leaf

Step 2 of `st:fm095-1:leaf-slices`. On a leaf with the cut-off weak
identities of the coordinate lists, smooth compact tensors approximate `F`
in L² while their covariant gradients approximate `W`. Hence `F` lies in the
closed graph with graph derivative `W`, in any orthonormal frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Sharp (X)
open Sharp.Frame
open Heat.Plane (Comparable)
open Heat.Plane.Exhaustion (χ)
open Sobolev (axis Gradient HasWeakDeriv)

variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M) {p q : ℕ}

/-- The change from coordinate lists to frame lists. -/
def change (p q : ℕ) (x : X) : ListSpace (p+q) →L[ℝ] ListSpace (p+q) :=
  LinearMap.toContinuousLinearMap
    ((components (L.e x) p q).toLinearMap ∘ₗ (components basis p q).symm.toLinearMap)

theorem change_apply (x : X) (U : Tensor X p q) :
    change L p q x (components basis p q U) = components (L.e x) p q U := by
  change components (L.e x) p q ((components basis p q).symm (components basis p q U)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem change_continuous : Continuous (change L p q) := by
  refine continuous_clm_apply.mpr fun v => ?_
  exact ((L.smooth_iff (fun _ => (components basis p q).symm v)).mp
    fun _ _ => contDiff_const).continuous

theorem list_measurable {F : X → Tensor X p q}
    (hF : AEStronglyMeasurable (fun x => components basis p q (F x)) volume) :
    AEStronglyMeasurable (L.list F) volume := by
  have h := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((change_continuous L (p := p) (q := q)).aestronglyMeasurable.prodMk hF)
  exact h.congr (.of_forall fun x => change_apply L x (F x))

theorem regular_symm {g : X → ListSpace (p+q)} (hg : ContDiff ℝ ∞ g) :
    Regular fun x => (components basis p q).symm (g x) := by
  intro I J
  have he : (fun x => Tensor.components basis p q ((components basis p q).symm (g x)) (I,J)) =
      fun x => g x (Fin.append I J) := by
    funext x
    rw [← components_append,LinearEquiv.apply_symm_apply]
  rw [he]
  exact (contDiff_piLp 2).mp hg _

/-- The frame list of a smooth compact coordinate list, as a test. -/
def testOf (g : X → ListSpace (p+q)) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Leaf.Test (p+q) where
  toFun := L.list fun x => (components basis p q).symm (g x)
  contDiff' := (L.smooth_iff _).mp (regular_symm hg)
  hasCompactSupport' := by
    refine HasCompactSupport.intro hk fun x hx => ?_
    change components (L.e x) p q ((components basis p q).symm (g x)) = 0
    rw [image_eq_zero_of_notMem_tsupport hx,map_zero,map_zero]
  tsupport_subset' := subset_univ _

private theorem gradient_norm {r : ℕ} (w : Gradient 2 (ListSpace r)) : ‖w‖ ≤ ‖w 0‖ + ‖w 1‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  nlinarith [mul_nonneg (norm_nonneg (w 0)) (norm_nonneg (w 1))]

private theorem scaled {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] {c : ℝ}
    {a : ℕ → X → E} {b : ℕ → X → E'} (h : ∀ n x, ‖a n x‖ ≤ c * ‖b n x‖)
    (hb : Tendsto (fun n => eLpNorm (b n) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n) 2 L.P.μ) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => ENNReal.ofReal (√K) * (ENNReal.ofReal c * eLpNorm (b n) 2 volume))
      atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.const_mul hb (Or.inr (ENNReal.ofReal_ne_top (r := c)))
    have h₂ := ENNReal.Tendsto.const_mul h₁ (Or.inr (ENNReal.ofReal_ne_top (r := √K)))
    simpa only [mul_zero] using h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le) ?_
  intro n
  exact (leaf_two L.P (a n)).1.trans (mul_le_mul_right
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (h n)) 2) _)

variable {F : X → Tensor X p q} {W : X → Tensor X p (q+1)}

/-- The rows of `W` in the frame of the leaf. -/
def frameRows (W : X → Tensor X p (q+1)) (x : X) : Gradient 2 (ListSpace (p+q)) :=
  WithLp.toLp 2 fun i => L.list (slot W i) x

private theorem list_mem {F : X → Tensor X p q}
    (hF : MemLp (fun x => components basis p q (F x)) 2 volume) : MemLp (L.list F) 2 volume :=
  MemLp.of_le_mul hF (list_measurable L hF.1) (.of_forall fun x => (frame_bounds L x (F x)).1)

private theorem leaf_mem {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : MemLp f 2 volume) :
    MemLp f 2 L.P.μ :=
  ⟨hf.1.mono_ac (withDensity_absolutelyContinuous _ _),
    (leaf_two L.P f).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

theorem frameRows_mem (hW : ∀ i, MemLp (fun x => components basis p q (slot W i x)) 2 volume) :
    MemLp (frameRows L W) 2 volume :=
  memLp_piLp_iff.mpr fun i => list_mem L (hW i)

private theorem value_step {g : ℕ → X → ListSpace (p+q)}
    (hg : ∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n))
    (h : Tendsto (fun n => eLpNorm (g n - fun x => components basis p q (F x)) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (⇑(testOf L (g n) (hg n).1 (hg n).2) - L.list F) 2 L.P.μ)
      atTop (𝓝 0) := by
  refine scaled L (c := listCost K (p+q)) (fun n x => ?_) h
  have he : (⇑(testOf L (g n) (hg n).1 (hg n).2) - L.list F) x =
      components (L.e x) p q ((components basis p q).symm (g n x)) -
        components (L.e x) p q (F x) := rfl
  rw [he,← map_sub]
  refine (frame_bounds L x _).1.trans_eq ?_
  rw [map_sub,LinearEquiv.apply_symm_apply]
  rfl

private theorem row_eq {g : X → ListSpace (p+q)} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (x : X) (i : Fin 2) : (L.rows (testOf L g hg hk) - frameRows L W) x i =
      components (L.e x) p q
        (slot (spatialGradient L.P fun y => (components basis p q).symm (g y)) i x -
          slot W i x) := by
  have h₁ : L.rows (testOf L g hg hk) x i =
      L.derivative (L.list fun y => (components basis p q).symm (g y)) x (axis i) := rfl
  have h₂ : frameRows L W x i = components (L.e x) p q (slot W i x) := rfl
  have h₃ : (L.rows (testOf L g hg hk) - frameRows L W) x i =
      L.rows (testOf L g hg hk) x i - frameRows L W x i := rfl
  rw [h₃,h₁,h₂,← list_slot L (regular_symm hg),map_sub]
  rfl

private theorem rows_step {g : ℕ → X → ListSpace (p+q)}
    (hg : ∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n))
    (hW : ∀ i, MemLp (fun x => components basis p q (slot W i x)) 2 volume)
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (g n) x (axis i) +
      slotMatrix L.P p q x i (g n x) - components basis p q (slot W i x)) 2 volume)
        atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (L.rows (testOf L (g n) (hg n).1 (hg n).2) - frameRows L W) 2 L.P.μ)
      atTop (𝓝 0) := by
  let f (n : ℕ) := testOf L (g n) (hg n).1 (hg n).2
  have hd (i : Fin 2) : Tendsto (fun n => eLpNorm (fun x => (L.rows (f n) - frameRows L W) x i)
      2 L.P.μ) atTop (𝓝 0) := by
    refine scaled L (c := listCost K (p+q)) (fun n x => ?_) (h i)
    rw [row_eq]
    refine (frame_bounds L x _).1.trans_eq ?_
    rw [map_sub,gradient_row L.P (hg n).1]
  have hs := (hd 0).add (hd 1)
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) ?_
  intro n
  have hm : MemLp (L.rows (f n) - frameRows L W) 2 L.P.μ :=
    (rows_mem L (f n)).sub (leaf_mem L (frameRows_mem L hW))
  have hc (i : Fin 2) := memLp_piLp_iff.mp hm i
  refine (eLpNorm_mono_real fun x => gradient_norm _).trans
    ((eLpNorm_add_le (hc 0).1.norm (hc 1).1.norm (by norm_num)).trans_eq ?_)
  rw [eLpNorm_norm,eLpNorm_norm]

theorem leaf_matrix (P : Comparable K) (p q : ℕ) (i : Fin 2) :
    Continuous fun x => slotMatrix P p q x i := by
  rw [← continuousOn_univ]
  refine slotMatrix_continuous (P := fun _ => P) (y := fun x : X => x) fun a b => ?_
  simp only [Spatial.gamma,Tensor.frameMatrix_apply]
  exact ((basis.dualBasis a).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((P.chart.smooth_christoffel.clm_apply (contDiffOn_const (c := basis i))).clm_apply
      (contDiffOn_const (c := basis b)))).continuousOn

/-- The identification of the graph derivative on one leaf. -/
theorem single (hF : MemLp (fun x => components basis p q (F x)) 2 volume)
    (hW : ∀ i, MemLp (fun x => components basis p q (slot W i x)) 2 volume)
    (h : ∀ n i, HasWeakDeriv volume ⊤ [axis i]
      (fun x => χ n x • components basis p q (F x))
      (fun x => χ n x • (components basis p q (slot W i x) -
        slotMatrix L.P p q x i (components basis p q (F x))) +
          fderiv ℝ (χ n) x (axis i) • components basis p q (F x))) :
    InGraph L F W := by
  obtain ⟨g,hg,h₀,h₁⟩ := approximation (leaf_matrix L.P p q) hF hW h
  obtain ⟨v,hv,hd⟩ := graph_limit L (r := p+q) (u := L.list F) (w := frameRows L W)
    (leaf_mem L (list_mem L hF)) (leaf_mem L (frameRows_mem L hW))
    (fun n => testOf L (g n) (hg n).1 (hg n).2) (value_step L hg h₀) (rows_step L hg hW h₁)
  exact ⟨v,hv,hd⟩

end Curvature.Optical.Planar.LeafSlices
