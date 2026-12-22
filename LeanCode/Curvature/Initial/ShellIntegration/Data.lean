import Curvature.Initial.ShellIntegration.Geometry

/-!
# Hypotheses for one high-shell integration

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The
exterior controls the qualitative bounds of the amplitudes. The
shell estimates impose no condition outside the one-sided shell.
No fixed angular width occurs in these hypotheses.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {b : Amplitude}
local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)


theorem bounded_of_exterior {b : Amplitude} (hc : Continuous b) {L B : ℝ}
    (hB : 0 ≤ B) (he : ∀ x : Space, L < ‖x‖ → ∀ w : Sphere, ‖b (x,w)‖ ≤ B) : Bounded b := by
  have hk : IsCompact (closedBall (0:Space) L ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable,max B K,hB.trans (le_max_left ..),?_⟩
  rintro ⟨x,w⟩
  rcases le_or_gt ‖x‖ L with hx|hx
  · exact (hK (x,w) ⟨mem_closedBall_zero_iff.mpr hx,trivial⟩).trans (le_max_right ..)
  exact (he x hx w).trans (le_max_left ..)

variable (ha : A1 u R₀) (hs : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)

include ha hs in
theorem flux_bounded (hb : Bounded b) (i : Fin 3) : Bounded (flux a σ b i) := by
  obtain ⟨B,hB,he⟩ := hb.bound
  refine bounded_of_exterior (flux_smooth a σ ha hs i).continuous (L := R₀) hB ?_
  intro x hx w
  rw [flux,X_exterior a σ ha hx.le,norm_mul,Complex.norm_real]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((PiLp.norm_apply_le w.val i).trans_eq (norm_eq_of_mem_sphere w))).trans (he _)

include ha hs in
theorem partial_zero {L : ℝ}
    (he : ∀ x : Space, L < ‖x‖ → ∀ w : Sphere, ∀ i : Fin 3, partialX i b (x,w) = 0)
    {x : Space} (hx : max R₀ L < ‖x‖) (w : Sphere) (i : Fin 3) :
    partialX i (flux a σ b i) (x,w) = 0 := by
  obtain ⟨hr,hl⟩ := max_lt_iff.mp hx
  have hh : (fun y => flux a σ b i (y,w)) =ᶠ[𝓝 x] fun y => b (y,w) * (w.val i : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr] with y hy
    rw [flux,X_exterior a σ ha (le_of_lt hy)]
  have hd := (Differentiate.slice hs w).differentiable (by simp) x
  have he' : fderiv ℝ (fun y => b (y,w)) x (Sobolev.axis i) = 0 := he _ hl _ i
  change fderiv ℝ (fun y => flux a σ b i (y,w)) x _ = _
  rw [hh.fderiv_eq (𝕜 := ℝ),fderiv_mul_const hd,smul_apply,he',smul_zero]

include ha hs in
theorem divergence_bounded (he : Exterior b) : Bounded (divergence a σ b) := by
  obtain ⟨L,hL⟩ := he
  have hc : Continuous (divergence a σ b) := by
    rw [show divergence a σ b = (fun z => ∑ i, partialX i (flux a σ b i) z)
      from funext fun _ => Finset.sum_apply ..]
    exact continuous_finsetSum _ fun i _ =>
      (Differentiate.partial_smooth (flux_smooth a σ ha hs i) i).continuous
  refine bounded_of_exterior hc (L := max R₀ L) le_rfl fun x hx w => ?_
  rw [divergence,Finset.sum_apply,Finset.sum_eq_zero (fun i _ =>
    partial_zero a σ ha hs hL hx w i),norm_zero]

structure Data (a : Phase g u R₀) (σ : Sign) (b : Amplitude) (A V Λ : ℝ) : Prop where
  affine : A1 u R₀
  smooth : ContMDiff M 𝓘(ℝ,ℂ) ∞ b
  bounded : Bounded b
  exterior : Exterior b
  size : 1 ≤ A
  pos : 0 < V
  scale : 1 ≤ Λ
  transverse : ∀ (w : Sphere) (x : Space),
    1/2 ≤ fderiv ℝ (fun y => p u σ (y,w)) x w.val
  fourth : ∀ ν : Sphere, eLpNorm (fun x => divergence a σ b (x,ν)) 4 volume ≤ ENNReal.ofReal (A*V)
  difference : ∀ w ν : Sphere,
    eLpNorm (fun x => divergence a σ b (x,w) - divergence a σ b (x,ν)) 2 volume ≤
      ENNReal.ofReal (A*V*dist w ν)
  scalar : ∀ f : D, Shell Λ f → extended (a.M σ f) ≤ ENNReal.ofReal A * ‖f.val‖ₑ
  main : ∀ f : D, Shell Λ f → extended (a.T σ bounded f) ≤ ENNReal.ofReal (A*V) * ‖f.val‖ₑ
  components : ∀ (i : Fin 3) (f : D), Shell Λ f →
    extended (a.T σ (flux_bounded a σ affine smooth bounded i) f) ≤ ENNReal.ofReal (A*V) * ‖f.val‖ₑ

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

include H

theorem A_pos : 0 < A := zero_lt_one.trans_le H.size
theorem Λ_pos : 0 < Λ := zero_lt_one.trans_le H.scale

theorem flux_bound (i : Fin 3) : Bounded (flux a σ b i) :=
  flux_bounded a σ H.affine H.smooth H.bounded i

theorem div_bound : Bounded (divergence a σ b) :=
  divergence_bounded a σ H.affine H.smooth H.exterior

theorem main_mem {f : D} (hf : Shell Λ f) : MemLp (a.T σ H.bounded f) 2 volume :=
  ScalarAssembly.mem_of_extended ENNReal.ofReal_lt_top (H.main f hf)

theorem scalar_mem {f : D} (hf : Shell Λ f) : MemLp (a.M σ f) 2 volume :=
  ScalarAssembly.mem_of_extended ENNReal.ofReal_lt_top (H.scalar f hf)

end Data
end Curvature.Initial.ShellIntegration
