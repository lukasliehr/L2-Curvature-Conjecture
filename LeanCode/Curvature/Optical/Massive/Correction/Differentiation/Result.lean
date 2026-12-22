import Curvature.Optical.Massive.Correction.Differentiation.Path
import Curvature.Optical.Massive.Correction.Differentiation.Solution

/-!
# Weak derivatives in the common graph and gradient spaces

For `st:a16-massive:correction`, differentiate both continuous paths
using their increment estimates. The frozen derivative is their
difference after applying the corrected gradient to the first path.
The strong derivatives and the weak identities refer to the same
two L² representatives.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Sharp (X time slab time_open)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time)
open Fourier.TimeSlices (length Represents WeakTime interval_integrable)
open EnergySpace (clock clock_eq)
open FaceTraces (Encoding H V G System L LCost)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η m C s b B : ℝ} {D : Block W}
    {F : Family C₀ h η s} {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : FaceTraces.CovectorData s b}
    (S : System F M Λ z) (d : FaceTraces.Data s W m)

omit [FiniteDimensional ℂ W] in
theorem input_weak {ι : Type*} [Fintype ι] {p q : ι → ℕ} {u : ℝ × X → Ambient p q}
    (J : Encoding W p q) (e : EnergySpace.Data F (J.bundle F) u)
    (hd : ∀ t, d.p t = J.read.compLpL 2 volume (e.components.trace t)) :
    WeakTime 0 s (d.p ∘ clock F) (inputDerivative J e) :=
  weak_of_increment F.time.1 (inputDerivative_bound J e).1 (input_increment J e d hd)

theorem corrected_bound (hD : D.Clifford) (hC : 0 ≤ C) (hΛ : ‖Λ‖ ≤ 2) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hinc : IncrementBound S d B)
    {p : ℝ → H W} (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s,
      d.p (clock F b)-d.p (clock F a) = ∫ t in a..b, p t)
    (a : ℝ) (ha : a ∈ Icc 0 s) (r : ℝ) (hr : r ∈ Icc 0 s) (har : a ≤ r) :
    ‖S.correctedGradient d (clock F r) - S.correctedGradient d (clock F a)‖ ≤
      (4 * LCost C b + 1) * ((∫ t in a..r, ‖p t‖) + (2*B)*(r-a)) := by
  have h₀ : clock F a ≤ clock F r := by rw [clock,clock,dif_pos ha,dif_pos hr]; exact har
  have h₁ := hinc _ _ h₀
  have hv (t : ℝ) (ht : t ∈ Icc 0 s) : (clock F t).val = t := by rw [clock,dif_pos ht]
  rw [hv a ha,hv r hr] at h₁
  let R := L (M (clock F r)) Λ (z.z (clock F r))
  have hl := FaceTraces.L_strong F M Λ z hC hΛ hb
  have ht := hl.bound (clock F r) (S.solution d (clock F r) - S.solution d (clock F a))
  have hx := ht.trans (mul_le_mul_of_nonneg_left (solution_bound S d hD hinc hi a ha r hr har)
    hl.nonneg)
  rw [map_sub] at hx
  have hsub := norm_sub_le_norm_sub_add_norm_sub
    (S.correctedGradient d (clock F r)) (R (S.solution d (clock F a))) (S.correctedGradient d (clock F a))
  refine hsub.trans ((add_le_add hx h₁).trans ?_)
  have hp := intervalIntegral.integral_nonneg (μ := volume) har
    (show ∀ x ∈ Icc a r, 0 ≤ ‖p x‖ from fun _ _ => norm_nonneg _)
  linarith only [hp,mul_nonneg hB (sub_nonneg.mpr har)]

structure Paths (p : ℝ → H W) (B : ℝ) (ξ : ℝ → V W) (w : ℝ → H (G W)) : Prop where
  mem : MemLp ξ 2 (time s)
  weak : WeakTime 0 s (S.solution d ∘ clock F) ξ
  bound : eLpNorm ξ 2 (time s) ≤ ENNReal.ofReal 4 *
    (eLpNorm p 2 (time s) + ENNReal.ofReal (2*B))
  gradientMem : MemLp w 2 (time s)
  gradientWeak : WeakTime 0 s (S.correctedGradient d ∘ clock F) w
  gradientBound : eLpNorm w 2 (time s) ≤ ENNReal.ofReal (4 * LCost C b + 1) *
    (eLpNorm p 2 (time s) + ENNReal.ofReal (2*B))
  frozen : ∀ᵐ t ∂time s, HasDerivAt
    (fun r => L (M (clock F r)) Λ (z.z (clock F r)) (S.solution d (clock F t)))
    (w t - L (M (clock F t)) Λ (z.z (clock F t)) (ξ t)) t

set_option maxHeartbeats 1250000 in
theorem solution (hD : D.Clifford) (hC : 0 ≤ C) (hΛ : ‖Λ‖ ≤ 2) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hinc : IncrementBound S d B)
    {p : ℝ → H W} (hp : MemLp p 2 (time s))
    (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s,
      d.p (clock F b)-d.p (clock F a) = ∫ t in a..b, p t) :
    ∃ ξ w, Paths S d p B ξ w := by
  have hl := FaceTraces.L_strong F M Λ z hC hΛ hb
  have hn := hl.nonneg
  obtain ⟨ξ,hm,hw,ha,he⟩ := controlled (F := S.solution d ∘ clock F) F.time
    ((S.solution_continuous d).comp_continuousOn (clock_on F)) hp
    (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ 2*B) (solution_bound S d hD hinc hi)
  obtain ⟨w,hm',hw',ha',he'⟩ := controlled (F := S.correctedGradient d ∘ clock F) F.time
    ((S.correctedGradient_continuous d hC hΛ hb).comp_continuousOn (clock_on F)) hp
    (by positivity : 0 ≤ 4 * LCost C b + 1) (by positivity : 0 ≤ 2*B)
    (corrected_bound S d hD hC hΛ hb hB hinc hi)
  refine ⟨ξ,w,hm,hw,he,hm',hw',he',?_⟩
  have ht : ∀ᵐ t ∂time s, t ∈ Ioo 0 s := by rw [time_open]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha,ha',ht] with t hx hy ht'
  have hc := (clock_on F).continuousAt (Icc_mem_nhds ht'.1 ht'.2)
  exact frozen (u := S.solution d ∘ clock F) (v := S.correctedGradient d ∘ clock F)
    (a := ξ t) (b := w t) hl hc (fun _ => rfl) hx hy

end Curvature.Optical.Massive.Correction.Differentiation
