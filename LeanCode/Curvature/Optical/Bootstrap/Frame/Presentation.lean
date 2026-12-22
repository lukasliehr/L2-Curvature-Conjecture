import Curvature.Optical.Bootstrap.Frame.Lapse
import Curvature.Optical.Bootstrap.Frame.Ordinary
import Curvature.Optical.Bootstrap.Prefix
import Curvature.Optical.ParallelFrame.Bounds

/-!
# The oriented parallel frame of a sharp prefix

Restrict the straightening to a single specified level. The determinant
of the transported frame in the graph basis stays positive by the
intermediate value theorem. The separately specified spacetime
orientation is transported by the broad-face result.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff)
open Sharp.Frame (Leaf SlabField frameLength basis Basis₂)
open Heat (Profiles)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Tensor (transition)

variable {K₀ η s h z : ℝ} {σ : Sign} {w₀ : Sphere} {p : Profiles} {C : Cutoff}

theorem frame_det_ne (e : Basis₂) : (transition e basis).det ≠ 0 := by
  have hh := congrArg Matrix.det (Tensor.transition_inv e basis).2
  rw [Matrix.det_mul,Matrix.det_one] at hh
  exact left_ne_zero_of_mul_eq_one hh

theorem positive_frame {K Λ : ℝ} (H : BroadFace s η h K Λ Space Space)
    (h₀ : ∀ x, 0 < (transition (H.e x) basis).det) (t : ℝ) (ht : t ∈ Icc 0 s) (x : X) :
    0 < (transition (H.frame t x) basis).det := by
  let f (r : ℝ) := (transition (H.frame r x) basis).det
  have hs : ContinuousOn f (Icc 0 s) := by
    have hc (i j) : ContinuousOn (fun r => transition (H.frame r x) basis i j) (Icc 0 s) :=
      fun r hr => (H.evolution.matrix_entry hr x i j).continuousWithinAt
    simp only [f,Matrix.det_fin_two]
    exact ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))
  have hi : 0 < f 0 := by rw [show f 0 = _ from congrArg
    (fun e => (transition e basis).det) (H.frame_zero x)]; exact h₀ x
  by_contra! h
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc' ht.1
    (hs.mono (Icc_subset_Icc_right ht.2)) (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨h,hi.le⟩)
  exact frame_det_ne (H.frame r x) hr

/-- Selection of one level, with the original branches and all their
quantitative and qualitative hypotheses retained. -/
structure Selection (C : Cutoff) (p : Profiles) (K₀ h η s : ℝ) where
  input : Prefix C p K₀ h η s
  duration : 0 < s
  positive : 0 < η
  sign : Sign
  direction : Sphere
  z : ℝ

namespace Selection

variable (A : Selection C p K₀ h η s)

def B := (A.input.positive A.duration).branch A.sign A.direction

theorem bounds : A.B.Bounds A.z p h η :=
  (A.input.positive A.duration).bounds A.sign A.direction A.z

theorem cap_metric : ((A.B.chart A.z).P 0).g = (A.B.P₀ A.z).g :=
  funext ((A.B.chart A.z).P_g (left_mem_Icc.mpr A.duration.le))

def broad : BroadFace s η h (broadCost K₀) (ratio K₀) Space Space where
  toChart := A.B.chart A.z
  size := ⟨A.positive,A.input.size.2⟩
  ray_size := A.input.ray
  one_le_K₀ := A.input.one.trans (le_broadCost (zero_lt_one.trans_le A.input.one))
  lapse_bound := A.bounds.differential.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_broadCost (zero_lt_one.trans_le A.input.one)) A.positive.le))
  ray := le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) A.bounds.rays
  ordinary_bound := A.bounds.three A.input.size
  e := Root.frame (A.B.P₀ A.z)
  smooth := Root.smooth _
  ortho y i j := by rw [A.cap_metric]; exact Root.ortho _ y i j
  oriented := A.bounds.oriented
  initial_bound := A.bounds.initial A.input.size

def setting : Hodge.Setting s Space Space where
  toGeometry := A.B.geometry A.z
  e := A.broad.frame
  parallel := ⟨A.broad.frame_smooth,fun _ ht _ => A.broad.frame_ortho (ClosedData.mem ht),
    A.broad.evolution.derivative⟩
  positive := positive_frame A.broad (Root.determinant (A.B.P₀ A.z))
  oriented _ hz := A.broad.frame_oriented hz

theorem phase : A.setting.u = -A.B.d.U := rfl
theorem level : A.setting.u₀ = -A.z := rfl

theorem initial (x : X) : A.setting.e 0 x = Root.frame (A.B.P₀ A.z) x :=
  A.broad.frame_zero x

theorem density {q : PlaneEvent} (hq : q ∈ ClosedData.cylinder 0 s X) :
    K₀⁻¹ ≤ A.setting.J q ∧ A.setting.J q ≤ K₀ := by
  let P := A.B.P A.z ⟨q.1,hq.1⟩
  have he : P.matrix q.2 = A.setting.gram q := by
    ext i j
    rw [A.setting.gram_apply]
    simp [Heat.Plane.Comparable.matrix,basis,Sobolev.axis]
    rfl
  change _ ≤ √(A.setting.gram q).det ∧ √(A.setting.gram q).det ≤ _
  rw [← he]
  exact P.density _

theorem rotation : CutTrace.gammaInitial A.setting = Root.initial (A.B.P₀ A.z) := by
  unfold CutTrace.gammaInitial Root.initial
  refine congrArg (CutTrace.listSize (1/2)) ?_
  funext i y
  have he : A.setting.e 0 = Root.frame (A.B.P₀ A.z) := funext A.initial
  unfold CutTrace.rotation Hodge.Setting.Γ Transported.rotation
  simp only [he,show basis i = Sobolev.axis i from by simp [basis,Sobolev.axis]]
  rfl

end Selection
end Curvature.Optical.Bootstrap
