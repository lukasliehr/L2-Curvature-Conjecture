import Curvature.Optical.Massive.FaceTraces.Paths

/-!
# Uniform estimates along the corrected paths

Use the half-order inclusion only on the corrected input.
The upper bounds are pointwise on the closed interval. In
particular no exceptional times are discarded at either cap.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Slice (half ChartEstimate)
open Graph (read Models)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def supLoss (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (K b : ℝ) :=
  (2 + 2*K + 2*(tensorCost W * (K+2) * b))*2

theorem supLoss_nonneg {K b : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) : 0 ≤ supLoss W K b := by
  have hh := tensorCost_pos (W := W)
  unfold supLoss
  positivity

private theorem combine {x y u v a w m K b t : ℝ} (ha : a ≤ 2*m)
    (hu : x ≤ 2*a) (hv : y + u + v ≤ K*a)
    (hw : w ≤ t*(K+2)*b*a) (hy : 0 ≤ y) (hd : 0 ≤ u)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    x + y + u + (v + (v + 2*w)) ≤ (2 + 2*K + 2*(t*(K+2)*b))*2*m := by
  calc
    _ ≤ (2 + 2*K + 2*(t*(K+2)*b))*a := by linarith only [hu,hv,hw,hy,hd]
    _ ≤ _ := by
      rw [mul_assoc _ 2 m]
      exact mul_le_mul_of_nonneg_left ha (by positivity)

variable [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m : ℝ} {D : Block W}
    {F : Family C₀ h η s} {M : ∀ t, Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : CovectorData s b}

def Pointwise (u : V W) (v w : H (G W)) (A : ℝ) :=
  ∃ (g : H (G W)) (v' w' : Y (G W)),
    HasWeakGradient ⊤ (Hs.physical zero_le_one u) g ∧
    MemLp (Hs.physical zero_le_one u) ⊤ volume ∧ MemLp g 4 volume ∧
    Hs.physical half.1.le v' = v ∧ Hs.physical half.1.le w' = w ∧
    ‖u‖ + lpNorm (Hs.physical zero_le_one u) ⊤ volume + lpNorm g 4 volume +
      (‖v'‖ + ‖w'‖) ≤ A

namespace System

variable (S : System F M Λ z) (d : Data s W m)

theorem pointwise (χ : Cutoff) (hK : 1 ≤ K) (hc : ∀ t, ChartEstimate (M t) K)
    (hΛ : ‖Λ‖ ≤ 2) (hb : 0 ≤ b) (t : Time s) :
    Pointwise (S.solution d t) (S.gradient d t) (S.correctedGradient d t)
      (supLoss W K b * m) := by
  obtain ⟨p,hp,hn⟩ := S.input_half d t
  obtain ⟨v,g,he,hw,hi,hg,hv⟩ := ordinary_half (M t) (hc t) p
  obtain ⟨w,hw',hb'⟩ := tensor_B (M t) χ (hc t) (z.z t) p
  let u := B (M t) (Hs.physical half.1.le p)
  have hu : S.solution d t = u := by rw [S.solution_eq,← hp]
  change Pointwise (S.solution d t) (grad (M t) (S.solution d t))
    (grad (M t) (S.solution d t) - Λ.compLpL 2 volume (tensor (z.z t) (S.solution d t))) _
  rw [hu]
  refine ⟨g,v,v-Flat.matrix (1/2) Λ w,hw,hi,hg,he,?_,?_⟩
  · rw [map_sub,matrix_physical,he,hw']
  have hh : ‖v-Flat.matrix (1/2) Λ w‖ ≤ ‖v‖ + 2 * ‖w‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl ((Flat.matrix_bound _ _).trans
      (mul_le_mul_of_nonneg_right hΛ (norm_nonneg w))))
  have ht := tensorCost_pos (W := W)
  have hl := hb'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (z.half t) (by positivity : 0 ≤ tensorCost W * (K + 2))) (norm_nonneg _))
  refine (add_le_add le_rfl (add_le_add le_rfl hh)).trans ?_
  exact combine hn (ordinary_bound (M t) p) hv hl lpNorm_nonneg lpNorm_nonneg
    hK hb ht.le

end System

omit [FiniteDimensional ℂ W] in
theorem Pointwise.mono {u : V W} {v w : H (G W)} {A B : ℝ}
    (h : Pointwise u v w A) (he : A ≤ B) : Pointwise u v w B := by
  obtain ⟨g,v',w',hg,hi,h₄,hv,hw,hn⟩ := h
  exact ⟨g,v',w',hg,hi,h₄,hv,hw,hn.trans he⟩

omit [FiniteDimensional ℂ W] in
theorem Pointwise.bounds {u : V W} {v w : H (G W)} {A : ℝ} (h : Pointwise u v w A) :
    ∃ g : H (G W), HasWeakGradient ⊤ (Hs.physical zero_le_one u) g ∧ MemLp g 4 volume ∧
      eLpNorm (Hs.physical zero_le_one u) ⊤ volume ≤ ENNReal.ofReal A ∧
      eLpNorm g 4 volume ≤ ENNReal.ofReal A := by
  obtain ⟨g,v',w',hg,hi,h₄,hv,hw,hn⟩ := h
  refine ⟨g,hg,h₄,?_,?_⟩
  · rw [← ofReal_lpNorm hi]
    apply ENNReal.ofReal_le_ofReal
    exact (le_add_of_nonneg_left (norm_nonneg u)).trans
      ((le_add_of_nonneg_right lpNorm_nonneg).trans
        ((le_add_of_nonneg_right (add_nonneg (norm_nonneg v') (norm_nonneg w'))).trans hn))
  rw [← ofReal_lpNorm h₄]
  exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left
    (add_nonneg (norm_nonneg u) lpNorm_nonneg)).trans
      ((le_add_of_nonneg_right (add_nonneg (norm_nonneg v') (norm_nonneg w'))).trans hn))

end Curvature.Optical.Massive.FaceTraces
