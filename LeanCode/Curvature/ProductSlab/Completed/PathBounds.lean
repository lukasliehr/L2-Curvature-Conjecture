import Curvature.ProductSlab.Completed.SmoothSizes
import Curvature.ProductSlab.Completed.ForcingCurves

/-!
# Compact estimates in the norms of the completed spaces

For `st:fd160-1:path-limit`. The first and the weighted compact estimates bound the norm of the path
of a smooth wave in `C(I;E₀)` and in `C(I;E_*)` by its value at one time and the norm of the source.
Hence smooth waves with converging data and sources have converging paths, and their face
derivatives are uniformly Cauchy over the faces.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Square Energy Graph sizeZ sizeOne sizeTwo metricSlope graphConstant
  energy_equivalence graph_equivalence)
open Wave.Normal

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} {f f' : ℝ × Space → ℂ}

section Faces

variable (D W) (φ : W.J × Space → ℂ)

/-- The face part `sup_H(‖∇_Pφ‖_{L²(H)} + ‖ℓφ‖_{L²(H)})` of the first energy. -/
def Data.firstFaces : ℝ≥0∞ :=
  ⨆ H : Face D W, H.norm 2 (herm H.screen φ) + H.norm 2 (herm H.rayLen φ)

/-- The face part `sup_H(‖∇_P dφ‖_{L²(H)} + ‖ℓ(dφ)‖_{L²(H)})` of the norm Y. -/
def Data.graphFaces : ℝ≥0∞ := ⨆ H : Face D W, H.derivNorm φ

end Faces

section Tools

variable {a b : ℝ} {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z]

theorem path_enorm_le {z : C(Icc a b, X)} {C : ℝ≥0∞} (h : ∀ t, ‖z t‖ₑ ≤ C) : ‖z‖ₑ ≤ C := by
  by_cases hC : C = ⊤
  · exact hC ▸ le_top
  · rw [← ofReal_norm,ENNReal.ofReal_le_iff_le_toReal hC]
    refine (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr fun t => ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal hC,ofReal_norm]
    exact h t

theorem enorm_le_path (z : C(Icc a b, X)) (t : Icc a b) : ‖z t‖ₑ ≤ ‖z‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (z.norm_coe_le_norm t)

theorem differences {v : ℕ → Y} {v₀ : Y} (h : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun p : ℕ × ℕ => ‖v p.1 - v p.2‖ₑ) atTop (𝓝 0) := by
  have h₁ := (cauchySeq_iff_tendsto_dist_atTop_0.mp h.cauchySeq)
  have h₂ := ENNReal.tendsto_ofReal h₁
  rw [ENNReal.ofReal_zero] at h₂
  exact h₂.congr fun p => by rw [dist_eq_norm,ofReal_norm]

/-- A sequence is Cauchy if its differences are bounded by those of two convergent sequences. -/
theorem bounded_differences {G : ℕ × ℕ → ℝ≥0∞} {v : ℕ → Y} {v₀ : Y} {w : ℕ → Z} {w₀ : Z}
    {A B : ℝ≥0∞} (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀)) (hA : A ≠ ⊤)
    (hB : B ≠ ⊤)
    (h : ∀ p : ℕ × ℕ, G p ≤ A * (‖v p.1 - v p.2‖ₑ + B * ‖w p.1 - w p.2‖ₑ)) :
    Tendsto G atTop (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.const_mul (a := A) ((differences hv).add
    (ENNReal.Tendsto.const_mul (a := B) (differences hw) (.inr hB))) (.inr hA)
  rw [mul_zero,add_zero,mul_zero] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le) h

theorem limit_of_differences [CompleteSpace X] {u : ℕ → X}
    (h : Tendsto (fun p : ℕ × ℕ => ‖u p.1 - u p.2‖ₑ) atTop (𝓝 0)) : ∃ x, Tendsto u atTop (𝓝 x) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_)
  have h₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h₁
  exact h₁.congr fun p => by rw [Function.comp_apply,toReal_enorm,dist_eq_norm]

theorem chain_bound {x y p q u v w A C : ℝ≥0∞} (h₁ : x ≤ A * y)
    (h₂ : y ≤ C * (p + u + q)) (h₃ : p + q ≤ A * w) (h₄ : u ≤ A * v) :
    x ≤ C * A ^ 2 * (w + v) := by
  calc x ≤ A * (C * (p + q + u)) := by
        rw [add_right_comm]
        exact h₁.trans (by gcongr)
    _ ≤ A * (C * (A * w + A * v)) := by gcongr
    _ = _ := by ring

end Tools

section Estimates

variable (hc : CommonChart D W Λ K ε M η) (h : StripField W.a W.b f) (h' : StripField W.a W.b f')
include hc

include h in
theorem CommonChart.path_bounds (s : W.J) :
    EnergyBounds D W (chartConstant K) η (f ∘ incl : W.J × Space → ℂ) s :=
  (hc.energy h.tests).2.1 s

/-- The first estimate for the path in `E₀` and the face derivatives. -/
theorem CommonChart.energy_estimate {F : ℝ → Square ℂ} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] F t) (s : W.J) :
    (⨆ t : W.J, sizeOne (D.leaf t) (h.energyPath hc.cut.normal t)) +
        D.firstFaces W (f ∘ incl : W.J × Space → ℂ) ≤ ENNReal.ofReal (chartConstant K) *
      (sizeOne (D.leaf s) (h.energyPath hc.cut.normal s) + D.sumNorm W F) := by
  have h₁ := (hc.path_bounds h s).first
  rw [sum_path hc h hF] at h₁
  simp only [← energy_path hc h]
  exact h₁

/-- The factor of the first estimate in the coordinate norms. -/
def energyFactor (Λ K : ℝ) : ℝ := chartConstant K * Λ ^ (5/2:ℝ)

theorem CommonChart.leaf_slice (t : W.J) :
    Restart.Completed.SliceMetric (D.leaf t) Λ (metricSlope D.leaf W.a W.b).toReal :=
  hc.sliceMetric t.2

/-- An estimate in the leaf norms of `E₀` gives one in the coordinate norms. -/
theorem CommonChart.energy_norms {F : SumForcing W.a W.b} {z : C(Icc W.a W.b, Energy)} (s : W.J)
    (hz : (⨆ t : W.J, sizeOne (D.leaf t) (z t)) ≤ ENNReal.ofReal (chartConstant K) *
      (sizeOne (D.leaf s) (z s) + D.sumNorm W F)) :
    ‖z‖ₑ ≤ ENNReal.ofReal (energyFactor Λ K) * (‖z s‖ₑ + ‖F‖ₑ) := by
  have hΛ := hc.cut.one_le_lam
  have h₀ : (0:ℝ) < Λ := zero_lt_one.trans_le hΛ
  have hC := one_le_chartConstant hc.cut.one_le
  have hp (p q : ℝ) : ENNReal.ofReal (Λ ^ p) * ENNReal.ofReal (Λ ^ q) =
      ENNReal.ofReal (Λ ^ (p + q)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add h₀]
  refine path_enorm_le fun t => ?_
  have e₁ := (energy_equivalence (hc.leaf_slice t) (z t)).2
  have e₂ := (energy_equivalence (hc.leaf_slice s) (z s)).1
  have e₄ := (le_iSup (fun t : W.J => sizeOne (D.leaf t) (z t)) t).trans hz
  rw [ofReal_norm] at e₁ e₂
  have e₅ : ENNReal.ofReal (Λ ^ (3/4:ℝ)) ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num))
  have e₆ : D.sumNorm W F ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ := by
    refine (hc.forcing_norms.1 F).1.trans ?_
    gcongr
  have e₈ : ENNReal.ofReal (energyFactor Λ K) =
      ENNReal.ofReal (chartConstant K) * ENNReal.ofReal (Λ ^ (5/4:ℝ)) ^ 2 := by
    rw [energyFactor,ENNReal.ofReal_mul (p := chartConstant K) (by linarith),pow_two,hp]
    norm_num
  rw [e₈]
  exact chain_bound (q := 0) e₁ (e₄.trans_eq (by rw [add_zero])) ((add_zero _).trans_le e₂) e₆

theorem CommonChart.energy_bound {F : SumForcing W.a W.b} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] F t) (s : W.J) :
    ‖h.energyPath hc.cut.normal‖ₑ ≤ ENNReal.ofReal (energyFactor Λ K) *
      (‖h.energyPath hc.cut.normal s‖ₑ + ‖F‖ₑ) :=
  hc.energy_norms s (le_self_add.trans (hc.energy_estimate h hF s))

/-- The weighted estimate for the path in `E_*`. -/
theorem CommonChart.graph_estimate {F : ℝ → HomOne} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] (F t).value) (s : W.J) {θ : ℝ} (h₁ : η ≤ θ)
    (h₂ : θ ≤ 1) (θ' : Ioc (0:ℝ) 1) :
    (⨆ t : W.J, sizeTwo (D.leaf t) (h.graphPath hc.cut.normal θ' t) +
        ENNReal.ofReal θ * sizeZ (D.leaf t) (h.position t)) ≤
      ENNReal.ofReal (3 * chartConstant K) *
        (sizeTwo (D.leaf s) (h.graphPath hc.cut.normal θ' s) + D.homNorm W F +
          ENNReal.ofReal θ * sizeZ (D.leaf s) (h.position s)) := by
  have h₃ := (hc.weighted h.tests s h₁ h₂).1
  rw [(hom_path hc h hF).1,Framed.Z₀] at h₃
  simp only [← graph_path hc h _ θ',← gradNorm_path h]
  exact h₃

/-- The factor of the weighted estimate in the coordinate norms. -/
def graphFactor (D : Data S) (W : Window S) (Λ K : ℝ) : ℝ := 3 * chartConstant K *
  (graphConstant Λ * (1 + (metricSlope D.leaf W.a W.b).toReal)) ^ 2

omit hc in
theorem graphConstant_ge (hΛ : 1 ≤ Λ) (L : ℝ) (hL : 0 ≤ L) : 1 ≤ graphConstant Λ * (1 + L) := by
  have h₁ : 1 ≤ graphConstant Λ := by
    rw [graphConstant]
    have h₂ : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
    have h₃ : 0 ≤ 4 / √3 := by positivity
    nlinarith
  nlinarith

/-- An estimate in the leaf norms of `E_*` gives one in the coordinate norms. -/
theorem CommonChart.graph_norms {F : HomForcing W.a W.b}
    {z : C(Icc W.a W.b, Graph (chartWeight η))} (s : W.J)
    (hz : (⨆ t : W.J, sizeTwo (D.leaf t) (z t) + ENNReal.ofReal (chartWeight η) *
      sizeZ (D.leaf t) (z t).position) ≤ ENNReal.ofReal (3 * chartConstant K) *
        (sizeTwo (D.leaf s) (z s) + D.homNorm W F +
          ENNReal.ofReal (chartWeight η) * sizeZ (D.leaf s) (z s).position)) :
    ‖z‖ₑ ≤ ENNReal.ofReal (graphFactor D W Λ K) *
      (‖z s‖ₑ + ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ) := by
  set G := graphConstant Λ * (1 + (metricSlope D.leaf W.a W.b).toReal) with hG
  have hG₁ : 1 ≤ G := graphConstant_ge hc.cut.one_le_lam _ ENNReal.toReal_nonneg
  have hC := one_le_chartConstant hc.cut.one_le
  refine path_enorm_le fun t => ?_
  have e₁ := (graph_equivalence (hc.leaf_slice t) (z t)).2
  have e₂ := (graph_equivalence (hc.leaf_slice s) (z s)).1
  have e₃ := (hc.forcing_norms.2.1 F).1
  have e₄ := (le_iSup (fun t : W.J => sizeTwo (D.leaf t) (z t) +
    ENNReal.ofReal (chartWeight η) * sizeZ (D.leaf t) (z t).position) t).trans hz
  rw [ofReal_norm,← hG] at e₁ e₂
  have hG₂ : 1 ≤ ENNReal.ofReal G := ENNReal.one_le_ofReal.mpr hG₁
  have e₅ : ENNReal.ofReal (graphFactor D W Λ K) =
      ENNReal.ofReal (3 * chartConstant K) * ENNReal.ofReal G ^ 2 := by
    rw [graphFactor,← hG,ENNReal.ofReal_mul (p := 3 * chartConstant K) (by linarith),
      ENNReal.ofReal_pow (p := G) (by linarith)]
  rw [e₅]
  exact chain_bound e₁ e₄ e₂ (e₃.trans (le_mul_of_one_le_left zero_le hG₂))

theorem CommonChart.graph_bound {F : HomForcing W.a W.b} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] (F t).value) (s : W.J) :
    ‖h.graphPath hc.cut.normal (chartWeight η)‖ₑ ≤ ENNReal.ofReal (graphFactor D W Λ K) *
      (‖h.graphPath hc.cut.normal (chartWeight η) s‖ₑ + ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ) := by
  have hp (t : W.J) : Graph.position (h.graphPath hc.cut.normal (chartWeight η) t) =
      h.position t := h.graph_position (h.vel hc.cut.normal) _ t
  refine hc.graph_norms s ?_
  simp only [hp]
  exact hc.graph_estimate h hF s hc.weight_ge (chartWeight η).2.2 (chartWeight η)

end Estimates
end Curvature.ProductSlab
