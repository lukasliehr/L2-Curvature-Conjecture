import Curvature.Optical.Massive.Slice.Transfer.Basic

/-!
# Area estimates for both shifts

Use the half-order graph of the differentiated bundle for the
last norm and the chart L⁴ weak gradient for the middle two terms.
The area and chart essential suprema are equal, and the same
orthonormal component class represents both.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Slice.Transfer

open Sharp (X hSize)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Graph (Models Shifted read graphCost graphCost_one)

variable {C₀ h η c C K : ℝ}

private theorem estimate_sum {a b d v f y z : ℝ≥0∞}
    (hK : 1 ≤ K) (hin : f ≤ ENNReal.ofReal (graphCost C) * y)
    (hout : z ≤ ENNReal.ofReal (graphCost C) * v)
    (h : a+b+d+v ≤ ENNReal.ofReal K * f) :
    a+b+d+z ≤ ENNReal.ofReal (transferCost C K) * y := by
  have he : 1 ≤ ENNReal.ofReal (graphCost C) := ENNReal.one_le_ofReal.mpr graphCost_one
  have hg : 0 ≤ graphCost C := zero_le_one.trans graphCost_one
  calc
    _ ≤ ENNReal.ofReal (graphCost C) * (a+b+d+v) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left' he) hout
    _ ≤ ENNReal.ofReal (graphCost C) *
        (ENNReal.ofReal K * (ENNReal.ofReal (graphCost C) * y)) :=
      mul_le_mul_right (h.trans (mul_le_mul_right hin _)) _
    _ = ENNReal.ofReal (K * graphCost C ^ 2) * y := by
      rw [ENNReal.ofReal_mul (zero_le_one.trans hK),ENNReal.ofReal_pow hg,sq]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

private theorem extended {W : Type*} [NormedAddCommGroup W]
    {V : Type*} [NormedAddCommGroup V] {u : X → W} {g : X → V}
    {a b : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K)
    (hu : MemLp u ⊤ volume) (h₄ : MemLp u 4 volume) (hg : MemLp g 4 volume)
    (hb : lpNorm u ⊤ volume + lpNorm u 4 volume + lpNorm g 4 volume + a ≤ K * b) :
    eLpNorm u ⊤ volume + eLpNorm u 4 volume + eLpNorm g 4 volume + ENNReal.ofReal a ≤
      ENNReal.ofReal K * ENNReal.ofReal b := by
  have he := ENNReal.ofReal_le_ofReal hb
  rwa [ENNReal.ofReal_add (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg) ha,
    ENNReal.ofReal_add (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg,
    ENNReal.ofReal_add lpNorm_nonneg lpNorm_nonneg,ofReal_lpNorm hu,ofReal_lpNorm h₄,
    ofReal_lpNorm hg,ENNReal.ofReal_mul (zero_le_one.trans hK)] at he

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {D : Block W} {P : Small C₀ h η} (M : Models D P C) (hd : D.Clifford)
    (N : Models D.extra P C)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

local notation "V" => Area P.toPlane W

/-- The area L∞ term belongs to the same field as the unweighted
chart entries. The weak derivative is taken with respect to dy. -/
def AreaEstimate {d : ℂ} (S : Shifted D P 0 1 d) (f : V) (B : ℝ) :=
  let u := M.pivotInverse S f
  let v := D.gradient₁ P.toPlane (M.inverse S f)
  ∃ g : L2Class 2 (Gradient 2 W),
    HasWeakGradient ⊤ (read P u) g ∧
    MemLp u ⊤ P.area ∧ MemLp (read P u) 4 volume ∧ MemLp g 4 volume ∧
    v ∈ D.extra.Hs P.toPlane hd.extra.metric (1/2) ∧
    eLpNorm u ⊤ P.area + eLpNorm (read P u) 4 volume + eLpNorm g 4 volume +
      D.extra.HsSize P.toPlane hd.extra.metric (1/2) v ≤
        ENNReal.ofReal B * D.HsSize P.toPlane hd.metric (1/2) f

include N in
theorem area (hK : 1 ≤ K) (hc : ChartEstimate M K)
    {d : ℂ} (S : Shifted D P 0 1 d) (hs : d = Complex.I ∨ d = -Complex.I)
    (f : V) (hf : f ∈ D.Hs P.toPlane hd.metric (1/2)) :
    AreaEstimate M hd S f (transferCost C K) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  obtain ⟨w,hw⟩ := (M.mem_half hd f).mp hf
  obtain ⟨v,g,he,hg,hi,h₄,hg₄,hb⟩ := hc S hs w
  rw [input hw S,gradient_read] at he
  rw [input hw S,value_read] at hg hi h₄ hb
  let u := M.pivotInverse S f
  let z := D.gradient₁ P.toPlane (M.inverse S f)
  have he' : eLpNorm u ⊤ P.area = eLpNorm (read P u) ⊤ volume :=
    (Sharp.Frame.leaf_top P.plane u).trans (eLpNorm_congr_ae (Graph.read_ae P u).symm)
  have hm : MemLp u ⊤ P.area :=
    ⟨(Lp.memLp u).1,he'.trans_lt hi.2⟩
  refine ⟨g,hg,hm,h₄,hg₄,(N.mem_half hd.extra z).mpr ⟨v,he⟩,?_⟩
  have h₁ := (M.half hd f).1
  have h₂ := (N.half hd.extra z).2
  rw [physical_size _ hw,← ofReal_norm] at h₁
  rw [physical_size _ he,← ofReal_norm] at h₂
  rw [he']
  exact estimate_sum hK h₁ h₂ (extended (norm_nonneg v) hK hi h₄ hg₄ hb)

end Curvature.Optical.Massive.Slice.Transfer
