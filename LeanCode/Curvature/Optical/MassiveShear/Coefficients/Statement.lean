import Curvature.Optical.MassiveShear.Coefficients.Plane

/-!
# The spatial derivatives in the optical chart

`st:fd116-1:coefficients`. All arrays are formed before the pullback, where a spatial derivative
gains one power of `(1+|x|²)^{1/2}`, and then carried to the labels `(v,y,θ)`. The order survives
under every mixed derivative in the labels, uniformly up to the caps. The rectangle of angles is
the compact set of a patch, and the interval of levels is `|v| ≤ V` with an arbitrary `V`.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open Massive (W₂)
open PhaseSlab (tau)
open Sharp (X)
open Sobolev (axis)

/-- An array of positive order is bounded with all its derivatives. -/
theorem Decay.mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Box} {s s' : ℝ}
    {f : ℝ × (ℝ × X) × X → F} (hf : Decay B s f) (hs : s' ≤ s) : Decay B s' f :=
  ⟨hf.smooth,fun m V => by
    obtain ⟨C,h₀,hC⟩ := hf.bound m V
    exact ⟨C,h₀,fun t ht w hw ϑ hϑ => (hC t ht w hw ϑ hϑ).trans (mul_le_mul_of_nonneg_left
      (weight_anti _ hs) h₀)⟩⟩

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- An array carried to the labels `(t,(v,y),θ)`. -/
def labels {F : Type} (u : ℝ × Space × X → F) (w : ℝ × (ℝ × X) × X) : F :=
  u (w.1,G.invA P w,w.2.2)

variable {G} (h : G.Exterior) (hc : G.Coordinates)
include h hc

/-- An array and its first derivative in `y`, at fixed time, level and angle. -/
theorem Exterior.first_label {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}
    {u : ℝ × Space × X → F} (hu : Symbol (G.box P.toWindow) s u) (V : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ v : ℝ, |v| ≤ V → ∀ y : X, ∀ ϑ ∈ P.K,
      ‖G.labels P u (t,(v,y),ϑ)‖ ≤ C * weight y ^ (-s) ∧
        ‖fderiv ℝ (fun y => G.labels P u (t,(v,y),ϑ)) y‖ ≤ C * weight y ^ (-(s+1)) := by
  obtain ⟨A,h₁,hA⟩ := hu.value
  obtain ⟨A',h₂,hA'⟩ := (h.label P hc hu).value
  obtain ⟨c,h₃,hc'⟩ := hc.weights P h V
  have h₄ : 0 < c := one_pos.trans_le h₃
  refine ⟨A * c ^ |s| + A' * c ^ |s+1|,by positivity,fun t ht v hv y ϑ hϑ => ⟨?_,?_⟩⟩
  · refine (hA t ht (G.invA P (t,(v,y),ϑ)) ϑ hϑ).trans ?_
    have h₅ := mul_le_mul_of_nonneg_left (weight_power h₃ (weight_pos _) (weight_pos _)
      (hc' t ht (v,y) hv ϑ hϑ).1 (hc' t ht (v,y) hv ϑ hϑ).2 s) h₁
    have h₆ := (weight_rpow_pos y (-s)).le
    refine h₅.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h₆
  · rw [show fderiv ℝ (fun y => G.labels P u (t,(v,y),ϑ)) y = _ from
      (h.label_deriv P hc hu.smooth ht v (P.subset hϑ) y).fderiv]
    refine (hA' t ht (G.invA P (t,(v,y),ϑ)) ϑ hϑ).trans ?_
    have h₅ := mul_le_mul_of_nonneg_left (weight_power h₃ (weight_pos _) (weight_pos _)
      (hc' t ht (v,y) hv ϑ hϑ).1 (hc' t ht (v,y) hv ϑ hϑ).2 (s+1)) h₂
    have h₆ := (weight_rpow_pos y (-(s+1))).le
    refine h₅.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h₆

/-- The derivatives at a fixed point `x` in the angle, in the weight of the labels. -/
theorem Exterior.angular_label {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}
    {u : ℝ × Space × X → F} (hu : Symbol (G.box P.toWindow) s u) (j : ℕ) (V : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ w : ℝ × X, |w.1| ≤ V → ∀ ϑ ∈ P.K,
      ‖iteratedFDeriv ℝ j (fun η => u (t,G.invA P (t,w,ϑ),η)) ϑ‖ ≤ C * weight w.2 ^ (-s) := by
  obtain ⟨A,h₁,hA⟩ := hu.angular j
  obtain ⟨c,h₃,hc'⟩ := hc.weights P h V
  refine ⟨A * c ^ |s|,by positivity,fun t ht w hw ϑ hϑ => (hA t ht _ ϑ hϑ).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_power h₃ (weight_pos _) (weight_pos _)
    (hc' t ht w hw ϑ hϑ).1 (hc' t ht w hw ϑ hϑ).2 s) h₁

omit h hc in
variable (G) in
/-- The conclusions of `st:fd116-1:coefficients` on a patch, for a block `D` such as `D₂`. A
quantity of order `s` is `O(r^{-s})` with all mixed derivatives in `(v,y,θ)`, uniformly in `t`. -/
structure Coefficients (h : G.Exterior) (hc : G.Coordinates) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    (D : Massive.Block W) : Prop where
  /-- `x(t,v,θ,y)` inverts `Φ_{t,θ}`. -/
  chart : ∀ t ∈ Icc 0 S, ∀ ϑ, (∀ x, G.invA P (t,G.mapA P (t,x,ϑ),ϑ) = x) ∧
    ∀ w, G.mapA P (t,G.invA P (t,w,ϑ),ϑ) = w
  /-- The inverse chart is jointly smooth up to the caps. -/
  smooth : ContDiffOn ℝ ∞ (G.invA P) (Icc 0 S ×ˢ univ ×ˢ P.W)
  /-- `(1+|x|²)^{1/2} ≍ r`. -/
  weights : ∀ V : ℝ, ∃ c : ℝ, 1 ≤ c ∧ ∀ t ∈ Icc 0 S, ∀ w : ℝ × X, |w.1| ≤ V → ∀ ϑ ∈ P.K,
    weight (G.invA P (t,w,ϑ)) ≤ c * weight w.2 ∧ weight w.2 ≤ c * weight (G.invA P (t,w,ϑ))
  /-- The columns are `Y = ∂_yx`. -/
  columns : ∀ t ∈ Icc 0 S, ∀ v, ∀ ϑ ∈ P.W, ∀ y,
    HasFDerivAt (fun y => G.invA P (t,(v,y),ϑ)) (G.labels P (G.columnA P) (t,(v,y),ϑ)) y
  /-- `M = A_i∂_{y^i}+B` is the expression of `D+i` for the metric `γ` in the frame `E`. -/
  operator : ∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W) (u : X → W) y,
    D.expr (h.plane P hc ht v hϑ) u y + Complex.I • u y =
      ∑ i, G.labels P (G.coeffA D P i) (t,(v,y),ϑ) (fderiv ℝ u y (axis i)) +
        G.labels P (G.coeffB D P) (t,(v,y),ϑ) (u y)
  /-- `f = (0,2^{-1/2}(d_Pτ)_E)`. -/
  source : ∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W) y,
    G.labels P (G.sourceA P) (t,(v,y),ϑ) = WithLp.toLp 2 (0,WithLp.toLp 2 fun a =>
      (((√2)⁻¹ * fderiv ℝ (fun y => tau G.phase (t,G.invA P (t,(v,y),ϑ)) (P.ang ϑ)) y
        ((h.plane P hc ht v hϑ).e y a) : ℝ) : ℂ))
  first_order : ∀ i, Decay (G.box P.toWindow) (1/2)
    fun w => G.labels P (G.coeffA D P i) w - flatA D i
  zero_order : Decay (G.box P.toWindow) (1/2) fun w => G.labels P (G.coeffB D P) w - flatB W
  source_decay : Decay (G.box P.toWindow) (5/2) (G.labels P (G.sourceA P))
  /-- `γ` is uniformly comparable to the identity. -/
  metric : ∃ c : ℝ, 1 ≤ c ∧ ∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W) y w,
    c⁻¹ * ‖w‖^2 ≤ (h.plane P hc ht v hϑ).g y w w ∧ (h.plane P hc ht v hϑ).g y w w ≤ c * ‖w‖^2
  christoffel : Decay (G.box P.toWindow) (3/2) (G.labels P G.christoffelA)
  /-- The section connection in the frame `E` along `∂_{y^i}`. -/
  connection : ∀ a b i, (∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W) y,
      (h.plane P hc ht v hϑ).omega y (axis i) a b =
        G.labels P (G.omegaA P a b) (t,(v,y),ϑ) (axis i)) ∧
    Decay (G.box P.toWindow) (3/2) fun w => G.labels P (G.omegaA P a b) w (axis i)
  /-- The Cartesian arrays `E_a`. -/
  frame : ∀ a, (∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W) y,
      G.labels P (G.screenA P a) (t,(v,y),ϑ) =
        G.labels P (G.columnA P) (t,(v,y),ϑ) ((h.plane P hc ht v hϑ).e y a)) ∧
    Decay (G.box P.toWindow) 0 (G.labels P (G.screenA P a))
  /-- `(∂_θΦ)|_x` is `O(r)` with bounded first derivatives in `y`. -/
  angles : ∀ V : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ v : ℝ, |v| ≤ V → ∀ y : X, ∀ ϑ ∈ P.K,
    ‖fderiv ℝ (fun η => G.mapA P (t,G.invA P (t,(v,y),ϑ),η)) ϑ‖ ≤ C * weight y ∧
    ‖fderiv ℝ (fun y => fderiv ℝ (fun η => G.mapA P (t,G.invA P (t,(v,y),ϑ),η)) ϑ) y‖ ≤ C
  /-- The components of `bN` in the labels `(v,y)`. -/
  radial : Decay (G.box P.toWindow) 0 (G.labels P (G.radialA P))
  spatial : Decay (G.box P.toWindow) 0 (G.labels P G.metricA)
  /-- `χ` in Cartesian slots with its angular derivatives at a fixed point `x`. -/
  second : ∀ (j : ℕ) (V : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ w : ℝ × X, |w.1| ≤ V →
    ∀ ϑ ∈ P.K, ‖iteratedFDeriv ℝ j (fun η => G.chiA P (t,G.invA P (t,w,ϑ),η)) ϑ‖ ≤
        C * weight w.2 ^ (-(3/2) : ℝ) ∧
      ‖iteratedFDeriv ℝ j (fun η => fderiv ℝ (fun x => G.chiA P (t,x,η))
        (G.invA P (t,w,ϑ))) ϑ‖ ≤ C * weight w.2 ^ (-(5/2) : ℝ)

/-- `st:fd116-1:coefficients`. The coefficients of `D+i` in the optical chart differ from the
Euclidean ones by `O(r^{-1/2})`, and the source is `O(r^{-5/2})`, with all mixed derivatives. -/
theorem optical_coefficients {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Massive.Block W) :
    G.Coefficients P h hc D where
  chart t ht ϑ := ⟨fun x => hc.inv_map P ht x ϑ,fun w => hc.map_inv P ht w ϑ⟩
  smooth := hc.inv_smooth P h
  weights := hc.weights P h
  columns t ht v ϑ hϑ y := by
    have h₁ := h.label_deriv P hc (Symbol.position (B := G.box P.toWindow)).smooth ht v hϑ y
    refine h₁.congr_fderiv ?_
    have h₂ : sx (fun z : ℝ × Space × X => z.2.1) (G.pointA P t v ϑ y) =
        ContinuousLinearMap.id ℝ Space :=
      (Symbol.hasFDerivAt_position (Symbol.position (B := G.box P.toWindow)).smooth ht _
        hϑ).unique (hasFDerivAt_id _)
    rw [sy,h₂]
    rfl
  operator t ht v ϑ hϑ u y := h.expr_eq P hc ht v hϑ D u y
  source t ht v ϑ hϑ y := by
    have h₁ := (h.label_deriv P hc (h.tauA P hc).smooth ht v hϑ y).fderiv
    refine congrArg (fun k => WithLp.toLp 2 (0,WithLp.toLp 2 k)) (funext fun a => ?_)
    refine congrArg (fun r : ℝ => (((√2)⁻¹ * r : ℝ) : ℂ)) ?_
    rw [h.plane_e P hc ht v hϑ y a]
    exact (congrArg (fun L => L (G.frameA P a (G.pointA P t v ϑ y))) h₁).symm
  first_order i := hc.pull P h (h.coeffA_sub D P hc i)
  zero_order := (hc.pull P h (h.coeffB_sub D P hc)).mono (by norm_num)
  source_decay := hc.pull P h (h.sourceA P hc)
  metric := by
    obtain ⟨c,h₁,hr⟩ := h.gamma_range P hc
    exact ⟨c,h₁,fun t ht v ϑ hϑ y w => hr _ (point_mem P ht v hϑ y) w⟩
  christoffel := hc.pull P h (h.christoffel P.toWindow)
  connection a b i := ⟨fun t ht v ϑ hϑ y => h.plane_omega P hc ht v hϑ y (axis i) a b,
    hc.pull P h (((h.omegaA P hc a b).clm_apply (Symbol.constant (axis i))).cast
      (by norm_num))⟩
  frame a := ⟨fun t ht v ϑ hϑ y => congrArg _ (h.plane_e P hc ht v hϑ y a).symm,
    hc.pull P h (h.screenA_zero P hc a)⟩
  angles V := by
    obtain ⟨C,h₀,hC⟩ := h.first_label P hc (h.map_angle P) V
    refine ⟨C,h₀,fun t ht v hv y ϑ hϑ => ?_⟩
    have h₁ := hC t ht v hv y ϑ hϑ
    rw [neg_neg,Real.rpow_one,neg_add_cancel,neg_zero,Real.rpow_zero,mul_one] at h₁
    have h₂ (y : X) : fderiv ℝ (fun η => G.mapA P (t,G.invA P (t,(v,y),ϑ),η)) ϑ =
        G.labels P (sθ (G.mapA P)) (t,(v,y),ϑ) :=
      (Symbol.hasFDerivAt_angle (h.mapA P).smooth ht _ (P.subset hϑ)).fderiv
    simp only [h₂]
    exact h₁
  radial := hc.pull P h (h.radialA P hc)
  spatial := hc.pull P h (h.metric_zero P.toWindow)
  second j V := by
    obtain ⟨A,h₁,hA⟩ := h.angular_label P hc (h.chiA P hc) j V
    obtain ⟨A',h₂,hA'⟩ := h.angular_label P hc (h.chiA P hc).dx j V
    refine ⟨A + A',add_nonneg h₁ h₂,fun t ht w hw ϑ hϑ => ⟨(hA t ht w hw ϑ hϑ).trans ?_,?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) (weight_rpow_pos _ _).le
    · have h₃ := hA' t ht w hw ϑ hϑ
      rw [show (-(3/2+1) : ℝ) = -(5/2) by norm_num] at h₃
      have h₄ : Filter.EventuallyEq (𝓝 ϑ)
          (fun η => fderiv ℝ (fun x => G.chiA P (t,x,η)) (G.invA P (t,w,ϑ)))
          fun η => sx (G.chiA P) (t,G.invA P (t,w,ϑ),η) := by
        filter_upwards [P.isOpen.mem_nhds (P.subset hϑ)] with η hη
        exact (Symbol.hasFDerivAt_position (h.chiA P hc).smooth ht _ hη).fderiv
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h₄ j).eq_of_nhds]
      exact h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁)
        (weight_rpow_pos _ _).le)

end Geometry
end Curvature.Optical.MassiveShear
