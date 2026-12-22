import Curvature.Optical.ParallelFrame.Estimates

/-!
# Uniform comparison with the initial coordinate arrays

The conclusion of `st:fd096-1:frame-evolution` uses the sum of
three separate essential suprema and the Frobenius norm on both
coordinate matrices. The same constant controls all strip points.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X time slab)
open Sharp.Frame (Basis₂ basis SlabField)
open Heat.Plane (Comparable Mat)

variable {s Λ K₀ h η : ℝ} {P : ℝ → Comparable Λ} {A : ℝ × X → X →L[ℝ] X}
    {e₀ : X → Basis₂} {e : ℝ → X → Basis₂} {K : SlabField 0 2}

def density (P : ℝ → Comparable Λ) (z : ℝ × X) := (P z.1).ρ z.2

def deviation (s : ℝ) (P : ℝ → Comparable Λ) (e : ℝ → X → Basis₂) :=
  eLpNorm (fun z => metric P z - 1) ⊤ (slab s) +
  eLpNorm (fun z => matrix e z - 1) ⊤ (slab s) +
  eLpNorm (fun z => density P z - 1) ⊤ (slab s)

def cost (K₀ Λ : ℝ) := (2*Λ+3) * (K₀+4*Λ^2)

theorem cost_pos (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) : 0 < cost K₀ Λ := by
  unfold cost
  positivity

theorem initial_le {F : X → Mat} {b : ℝ} (hb : 0 ≤ b) (hc : Continuous F)
    (hf : eLpNorm (fun x => F x - 1) ⊤ volume ≤ ENNReal.ofReal b) (x : X) :
    ‖F x - 1‖ ≤ b := by
  have ha : ∀ᵐ y ∂(volume : Measure X), ‖F y - 1‖ ≤ b := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun y => F y - 1) volume] with y hy
    have hh := hy.trans hf
    rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff hb] at hh
  have hx := Measure.dense_of_ae ha x
  have hcl : IsClosed {x | ‖F x - 1‖ ≤ b} := isClosed_le (hc.sub continuous_const).norm continuous_const
  rwa [hcl.closure_eq] at hx

theorem slab_le {E : Type*} [NormedAddCommGroup E] {f : ℝ × X → E} {b : ℝ}
    (h : ∀ z ∈ strip s, ‖f z‖ ≤ b) : eLpNorm f ⊤ (slab s) ≤ ENNReal.ofReal b := by
  apply eLpNormEssSup_le_of_ae_bound
  have ht : ∀ᵐ t ∂time s, t ∈ Icc 0 s := ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
  exact h z ⟨hz,mem_univ _⟩

namespace Evolution

variable (d : Evolution s P A e₀ e)
    (hc : ContinuousOn (fun z : ℝ × X => (P z.1).g z.2) (strip s))
    (ha : ∀ z ∈ strip s, ∀ v w : X, (P z.1).g z.2 (A z v) w = bilinear (K z) v w)
    (hg : ∀ t ∈ Icc 0 s, ∀ x v w, HasDerivWithinAt (fun r => (P r).g x v w)
      (2 * bilinear (K (t,x)) v w) (Icc 0 s) t)
    (hK : 1 ≤ K₀) (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hk : ∀ x, kStar s P K x ≤ Λ*h)
    (hm : eLpNorm (fun x => (P 0).matrix x - 1) ⊤ volume ≤ ENNReal.ofReal (K₀*η))
    (hf : eLpNorm (fun x => Tensor.transition (e₀ x) basis - 1) ⊤ volume ≤ ENNReal.ofReal (K₀*η))

include d hc ha hg hK hh hη hk hm hf

theorem pointwise (z : ℝ × X) (hz : z ∈ strip s) :
    let b := (K₀+4*Λ^2)*(h+η)
    ‖metric P z - 1‖ ≤ b ∧ ‖matrix e z - 1‖ ≤ b ∧
    ‖density P z - 1‖ ≤ (2*Λ+1)*b := by
  have hp := (P 0).pos
  have hm₀ : ‖metric P (0,z.2) - 1‖ ≤ K₀*η :=
    initial_le (by positivity) (continuous_matrix fun i j => ((P 0).matrix_smooth i j).continuous)
      hm _
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr d.duration.le
  have he : Continuous (fun x => matrix e (0,x)) :=
    d.matrix_smooth.continuousOn.comp_continuous (f := fun x => (0,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨h₀,mem_univ _⟩)
  have he₀ : ‖matrix e (0,z.2) - 1‖ ≤ K₀*η :=
    initial_le (by positivity) he (by simpa only [matrix,d.initial] using hf) _
  let b := (K₀+4*Λ^2)*(h+η)
  have hm' : ‖metric P z - 1‖ ≤ b := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (metric P (0,z.2)) _).trans
      ((add_le_add (d.metric_change hc ha hg hz.1 z.2) hm₀).trans ?_)
    unfold b
    nlinarith only [mul_le_mul_of_nonneg_left (hk z.2) hp.le,
      mul_nonneg (zero_le_one.trans hK) hh,mul_nonneg (sq_nonneg Λ) hη]
  refine ⟨hm',?_,?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (matrix e (0,z.2)) _).trans
      ((add_le_add (d.frame_change hc ha hz.1 z.2) he₀).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (hk z.2) hp.le,
      mul_nonneg (zero_le_one.trans hK) hh,mul_nonneg (sq_nonneg Λ) hη,mul_nonneg (sq_nonneg Λ) hh]
  rw [Real.norm_eq_abs]
  exact (density_le (d.orthogonal hz.1 z.2)).trans (mul_le_mul_of_nonneg_left hm' (by positivity))

theorem uniform :
    deviation s P e ≤ ENNReal.ofReal (cost K₀ Λ * (h+η)) := by
  have hb := d.pointwise hc ha hg hK hh hη hk hm hf
  have := (P 0).pos
  refine (add_le_add (add_le_add (slab_le (fun z hz => (hb z hz).1))
    (slab_le (fun z hz => (hb z hz).2.1))) (slab_le (fun z hz => (hb z hz).2.2))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold cost
  congr 1
  ring

end Evolution

end Curvature.Optical.ParallelFrame
