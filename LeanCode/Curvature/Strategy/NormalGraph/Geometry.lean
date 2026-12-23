import Curvature.Strategy.NormalGraph.Distortion

/-!
# Volume, faces and volume radius in normal labels

Lemma `st:strategyoftheproof:normal-distortion:geometry`, conclusion. Uniqueness of the normal
product through a leaf makes the given product a diffeomorphism up to both caps. Balls of radius
`e^{-d}ρ` for the initial metric lie in the balls of radius `ρ` for the metric at a later time, and
the volume measure in the labels is constant.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X volumeMeasure)
open LeafHessian (rate distortion)
open NormalLapse (leaf)
open NormalLapse.Product (G n)
open Temporal (Leaf inclusion)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)
    {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {F : ℝ × N → M} (P : NormalLapse.Product (V := X) A g J t F)

include h in
/-- The inverse of a normal product is smooth up to the caps, jointly with the clock. -/
theorem label_smooth [T2Space M] :
    Temporal.SmoothInverse A t (parametrization P).label ∧
      ContMDiff A S ∞ (parametrization P).label := by
  obtain ⟨r,hr,_⟩ := J.proper
  let s : J := ⟨r,hr⟩
  let Q := parametrization P
  let d := Q.diffeo h.space s
  have H := h.space.labelled_product h.clock h.cauchy_time d
  let G := h.space.labelled h.clock h.cauchy_time d
  have R : Temporal.Parametrization A g J t G := H.1
  have he : EqOn F G (J.carrier ×ˢ univ) := H.2.2.2.2 F Q (fun _ => rfl)
  have hl : Q.label = R.label := by
    funext p
    obtain ⟨⟨u,z⟩,rfl⟩ := Q.homeo.surjective p
    change Q.label (F (u.val,z)) = R.label (F (u.val,z))
    refine (Q.label_map u z).trans ?_
    rw [he (show (u.val,z) ∈ J.carrier ×ˢ (univ : Set N) from ⟨u.property,mem_univ _⟩)]
    exact (R.label_map u z).symm
  rw [hl]
  exact H.2.2.2.1 R

omit [IsManifold 𝓘(ℝ,X) ∞ N] in
include h P in
/-- The two caps are the two boundary faces of the label product. -/
theorem boundary_iff {s : ℝ} (hs : s ∈ J.carrier) (x : N) :
    (A).IsBoundaryPoint (F (s,x)) ↔ s = a ∨ s = b := by
  have hb : F (s,x) ∈ (A).boundary M ↔ F (s,x) ∈ t ⁻¹' ({a,b} : Set ℝ) := by rw [h.boundary_eq]
  rw [mem_preimage,P.level s hs x] at hb
  exact hb

section Radius
variable [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

/-- The volume radius of a leaf is that of the labels with the pulled back metric. -/
theorem radius_label [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (s : J) : volumeRadius (P.slice_metric s.property) 1 = h.v s :=
  letI : SecondCountableTopology (Leaf J t s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  IsometricPullback.volumeRadius_eq ((parametrization P).diffeo h.space s)
    (P.slice_metric s.property) (h.level s).spatial
    ((parametrization P).metric_pullback h.space s).symm 1

/-- Two metrics with the same volume and `g₁ ≤ e^{2d} g₀`. The ball of radius `e^{-d}ρ` for `g₀`
lies in the ball of radius `ρ` for `g₁`, so the volume radius decreases at most by `e^{-3d}`. -/
theorem radius_bound [T2Space N] {g₀ g₁ : BilinearField S N} (h₀ : IsRiemannian S g₀)
    (h₁ : IsRiemannian S g₁) (hμ : volumeMeasure h₁ = volumeMeasure h₀) {d v : ℝ} (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hc : ∀ x (w : TangentSpace S x), g₁ x w w ≤ Real.exp (2*d) * g₀ x w w)
    (hr : ENNReal.ofReal v ≤ volumeRadius h₀ 1) :
    ENNReal.ofReal (v * Real.exp (-(3*d))) ≤ volumeRadius h₁ 1 := by
  rw [volumeRadius.ofReal_le_iff h₀ hv] at hr
  rw [volumeRadius.ofReal_le_iff h₁ (by positivity)]
  intro x ρ hρ
  have hb : h₀.spatialBall x (Real.exp (-d) * ρ) ⊆ h₁.spatialBall x ρ := by
    have hq (y : N) (w : TangentSpace S y) : Real.exp (-d) ^ 2 * g₁ y w w ≤ g₀ y w w := by
      have he : Real.exp (-d) ^ 2 * Real.exp (2*d) = 1 := by
        rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_zero]
        exact congrArg Real.exp (by ring)
      refine (mul_le_mul_of_nonneg_left (hc y w) (sq_nonneg _)).trans_eq ?_
      rw [← mul_assoc,he,one_mul]
    exact volumeRadius.short_ball_subset h₁ h₀ h₁ (Real.exp_pos _) hρ.2 (fun y _ w => hq y w)
      fun y _ w => hq y w
  have hle : Real.exp (-d) * ρ ≤ 1 :=
    mul_le_one₀ (Real.exp_le_one_iff.mpr (by linarith)) hρ.1.le hρ.2
  rw [hμ]
  refine le_trans (le_of_eq ?_) ((hr x _ ⟨mul_pos (Real.exp_pos _) hρ.1,hle⟩).trans
    (measure_mono hb))
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc]
  congr 4
  push_cast
  ring

end Radius

/-- **Lemma** `st:strategyoftheproof:normal-distortion:geometry`. The slab lies over `[0,T]`, with
label space `ℝ³`. The function `rate P s x` is `n|k|` at the label `x` and `D` is its largest time
integral. The last bound is stated for the radii of the leaves themselves. The restriction `T ≤ 1`
is not used. -/
theorem normal_distortion_geometry [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {T : ℝ} (h : MaximalSlab g J t 0 T o) {F : ℝ × X → M}
    (P : NormalLapse.Product (V := X) A g J t F) :
    let D := distortion P
    (∀ (s : J) x, Initial.trace (P.slice_metric s.property) (P.second s) x = 0) ∧
    (∀ a b K : ℝ, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ K → D a < ⊤ →
      (∀ s ∈ Icc a b, ∀ x, rate P s x ≤ K) → (∀ s ∈ Icc a b, D s < ⊤) ∧
        LipschitzOnWith K.toNNReal (fun s => (D s).toReal) (Icc a b)) ∧
    D 0 = 0 ∧
    (∀ s r : J, volumeMeasure (P.slice_metric s.property) =
      volumeMeasure (P.slice_metric r.property)) ∧
    (Temporal.SmoothInverse A t (parametrization P).label ∧
      ContMDiff A S ∞ (parametrization P).label ∧
      ∀ s ∈ J.carrier, ∀ x, (A).IsBoundaryPoint (F (s,x)) ↔ s = 0 ∨ s = T) ∧
    ∀ d : ℝ, 0 ≤ d → D T ≤ ENNReal.ofReal d →
      (∀ s ∈ Icc 0 T, ∀ x (v : TangentSpace S x),
        Real.exp (-(2*d)) * G A g F 0 x v v ≤ G A g F s x v v ∧
          G A g F s x v v ≤ Real.exp (2*d) * G A g F 0 x v v) ∧
      ∀ s₀ : J, s₀.val = 0 → 1/2 ≤ h.v s₀ →
        ∀ s : J, ENNReal.ofReal (1/2 * Real.exp (-(3*d))) ≤ h.v s := by
  intro D
  have hm := product_maximal h P
  refine ⟨hm,fun a b K ha _ _ hK hD hb => distortion_window P hK ha hD hb,distortion_zero P,
    fun s r => P.volume_eq b₃ hm s r,⟨(label_smooth h P).1,(label_smooth h P).2,
      fun s hs x => boundary_iff h P hs x⟩,fun d hd hD => ?_⟩
  have hc := fun s hs => metric_comparison P (s := s) h.interval hd hD hs
  refine ⟨hc,fun s₀ h₀ hv s => ?_⟩
  rw [← radius_label h P] at hv ⊢
  refine radius_bound (P.slice_metric s₀.property) (P.slice_metric s.property)
    (P.volume_eq b₃ hm s s₀) hd one_half_pos.le (fun x w => ?_) ?_
  · rw [h₀]
    exact (hc s (h.interval ▸ s.property) x w).2
  · rwa [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end Curvature.Strategy.NormalGraph
