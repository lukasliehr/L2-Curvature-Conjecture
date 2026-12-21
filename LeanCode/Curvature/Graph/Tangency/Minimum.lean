import Curvature.Graph.Tangency.Strict
import Curvature.Graph.Extremum

/-!
# A local strong minimum principle

For `sc:graph:tangency`, control the lower-order error by the
value and slope of the nonnegative height difference. No sign
assumption is needed on any zeroth-order coefficient.
-/

open Filter Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

open Sobolev (axis)
open RicciCoordinates (Mat)

variable {w : X → ℝ} {O : Set X} {x : X} {K : ℝ}

theorem minimum_test (ho : IsOpen O) (hw : ContDiffOn ℝ ∞ w O) (hx : x ∈ O)
    {A : Mat 3} (ha : A.PosDef) {ε : ℝ} {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : IsLocalMin (w - ε • f) x) :
    fderiv ℝ w x = ε • fderiv ℝ f x ∧
      ε * contraction A f x ≤ contraction A w x := by
  have he : fderiv ℝ (w - ε • f) =ᶠ[𝓝 x] fderiv ℝ w - ε • fderiv ℝ f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have hd := hf.differentiable (by simp) y
    rw [fderiv_sub ((hw.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      (hd.const_smul ε),fderiv_const_smul hd]
    rfl
  have hd := ((hw.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)
  have hc := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs : ContDiffAt ℝ ∞ (w - ε • f) x :=
    (hw.contDiffAt (ho.mem_nhds hx)).sub (hf.contDiffAt.const_smul ε)
  have h₁ := hm.fderiv_eq_zero
  rw [he.eq_of_nhds,Pi.sub_apply,Pi.smul_apply,sub_eq_zero] at h₁
  refine ⟨h₁,sub_nonneg.mp ?_⟩
  have hh : contraction A (w - ε • f) x = contraction A w x - ε * contraction A f x := by
    rw [contraction,contraction,contraction,he.fderiv_eq,
      fderiv_sub hd (hc.const_smul ε),fderiv_const_smul hc]
    simp only [sub_apply,smul_apply,
      smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hh]
  exact minimum_nonneg ha hs hm

theorem no_touch (ho : IsOpen O) (hw : ContDiffOn ℝ ∞ w O) (hx : x ∈ O)
    (hn : 0 ≤ w x) {A : Mat 3} (ha : A.PosDef) (hk : 0 ≤ K)
    (he : contraction A w x ≤ K * (|w x| + ‖fderiv ℝ w x‖))
    {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hstrict : K * (f x + ‖fderiv ℝ f x‖) < contraction A f x)
    (hle : w x ≤ ε * f x) (hm : IsLocalMin (w - ε • f) x) : False := by
  obtain ⟨hd,hc⟩ := minimum_test ho hw hx ha hf hm
  rw [hd,norm_smul,Real.norm_of_nonneg hε.le,abs_of_nonneg hn] at he
  apply (mul_lt_mul_of_pos_left hstrict hε).not_ge
  refine (hc.trans he).trans ?_
  rw [mul_left_comm ε K,mul_add ε]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hle _) hk

theorem strong_min {A : X → Mat 3} (ho : IsOpen O) (hz : 0 ∈ O)
    (hw : ContDiffOn ℝ ∞ w O) (h₀ : w 0 = 0) (hn : ∀ x ∈ O, 0 ≤ w x)
    (ha : ContinuousOn A O) (hp : ∀ x ∈ O, (A x).PosDef) (hk : 0 ≤ K)
    (he : ∀ x ∈ O, contraction (A x) w x ≤ K * (|w x| + ‖fderiv ℝ w x‖)) :
    ∀ᶠ x in 𝓝 (0:X), w x = 0 := by
  by_contra hne
  obtain ⟨z,y,ρ,hr,hs,hb,hy,hy₀⟩ := positive_ball ho hz hw.continuousOn h₀ hn hne
  have ht : shell z ρ ⊆ O := fun _ hx => hs hx.1
  have hym : y ∈ shell z ρ :=
    ⟨mem_closedBall.mpr hy.le,fun h => by have := mem_ball.mp h; linarith⟩
  obtain ⟨a,ha',hstrict⟩ := strict_barrier hk hr ⟨y,hym⟩ (ha.mono ht) (fun _ hx => hp _ (ht hx))
  obtain ⟨ε,x,hε,hx,hle,hm⟩ := touch ho hw.continuousOn hn hr hs hb hy hy₀ ha'
  have hx' := ht hx
  exact no_touch ho hw hx' (hn x hx') (hp x hx') hk (he x hx') hε (barrier_smooth a z)
    (hstrict x hx) hle hm

end Curvature.Graph.Tangency
