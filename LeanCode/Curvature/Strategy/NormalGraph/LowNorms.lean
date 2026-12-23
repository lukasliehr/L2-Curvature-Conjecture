import Curvature.Strategy.NormalGraph.SliceNorms

/-!
# Low geometric norms under provisional distortion

Lemma `st:strategyoftheproof:normal-distortion:low-norms`. The bounds `|k| ≤ |A|`,
`|∇k| ≤ |∂A| + 2√2|A|²` and `|Ric| ≤ |R|/2 + |A|²` hold at every point of a leaf. The Sobolev
inequality in the labels and interpolation between `L²` and `L⁶` control `|A|²` in `L²`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalLapse.Product (G)
open Tensor (ofFormField covariantDerivative)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u
variable (S : Slab.{u})

/-- The square of the connection in `L²` of a leaf. -/
theorem slice_square {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {Q δ : ℝ} (hQ : 1 ≤ Q) (hδ : 0 ≤ δ) (s : S.J) (hc : Comparable (G A₄ S.g F s) Q)
    (h₀ : S.slice 2 (S.len S.A) s ≤ ENNReal.ofReal δ)
    (h₁ : S.slice 2 (S.len (S.grad S.A)) s ≤ ENNReal.ofReal δ) :
    S.slice 2 (fun p => S.len S.A p ^ 2) s ≤
      ENNReal.ofReal (Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2) := by
  have hq : (0:ℝ) ≤ Q := zero_le_one.trans hQ
  have hs := Sobolev.S₃_pos.le
  have hD : 0 ≤ Sobolev.S₃ * Q ^ (3/2:ℝ) := mul_nonneg hs (Real.rpow_nonneg hq _)
  have h₆ : S.slice 6 (S.len S.A) s ≤ ENNReal.ofReal (Sobolev.S₃ * Q ^ (3/2:ℝ) * δ) := by
    refine (slice_six S P S.A_smooth hQ s hc (h₀.trans_lt ENNReal.ofReal_lt_top)).trans ?_
    rw [ENNReal.ofReal_mul hD]
    exact mul_le_mul_right h₁ _
  have hm : Measurable fun z : S.Leaf S.zero => S.len S.A (S.X (s,z)) :=
    ((S.len_continuous fun a => (S.A_smooth a).mdifferentiable.continuous).comp
      (S.home.continuous.comp (Continuous.prodMk_right s))).measurable
  have h := Optical.Lapse.eLpNorm_four hm hδ hD h₀ h₆
  rw [Slab.slice,Optical.Lapse.eLpNorm_square]
  refine h.trans_eq ?_
  rw [Real.mul_rpow hs (Real.rpow_nonneg hq _),← Real.rpow_mul hq]
  norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Basis ι ℝ X)

/-- **Lemma** `st:strategyoftheproof:normal-distortion:low-norms`. The slab `S` lies over `[0,τ]`
with an adapted frame, and `P` is a normal product with labels in `ℝ³`. The second form, its
Levi-Civita derivative and the Ricci tensor are those of the metric `g(s)` in the labels, with the
volume of `g(s)`. The hypothesis on the curvature is needed at the given time only. The
restriction `τ ≤ 1` is not used. -/
theorem low_norms {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {Q δ : ℝ} (hQ : 1 ≤ Q) (hc : ∀ s : S.J, Comparable (G A₄ S.g F s) Q)
    (hδ : δ ∈ Icc (0:ℝ) 1)
    (h : S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len S.A) + S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.full S.A)) ≤
      ENNReal.ofReal δ) (s : S.J) :
    let a := S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len S.A)
    let b := S.mixed (Ioo 0 S.τ) ⊤ 2 (S.len (S.full S.A))
    let hg := P.slice_metric s.property
    let κ := ofFormField (P.second s)
    let norm (q : ℝ≥0∞) (f : X → ℝ) := eLpNorm f q (volumeMeasure hg)
    norm 2 (fun x => hg.tensorNorm (κ x)) ≤ a ∧
    norm 6 (fun x => hg.tensorNorm (κ x)) ≤ ENNReal.ofReal (Sobolev.S₃ * Q ^ (3/2:ℝ)) * b ∧
    norm 2 (fun x => hg.tensorNorm (covariantDerivative c hg.toSmoothMetric κ x)) ≤
      b + ENNReal.ofReal (2 * √2 * Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2) ∧
    (S.slice 2 (S.len S.R) s ≤ ENNReal.ofReal δ →
      norm 2 (fun x => hg.tensorNorm (κ x)) +
        norm 2 (fun x => hg.tensorNorm (covariantDerivative c hg.toSmoothMetric κ x)) +
        norm 2 (fun x => hg.tensorNorm (hg.ricciJetTensor 0 x)) ≤
      ENNReal.ofReal ((2 + (2 * √2 + 1) * Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ)) * δ)) := by
  intro a b hg κ norm
  let L := label_level P s
  have hq : (0:ℝ) ≤ Q := zero_le_one.trans hQ
  have hK : 0 ≤ Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) :=
    mul_nonneg (Real.rpow_nonneg Sobolev.S₃_pos.le _) (Real.rpow_nonneg hq _)
  have hC := S.len_continuous fun a => (S.A_smooth a).mdifferentiable.continuous
  have hC₁ := S.len_continuous fun a => (Slab.grad_smooth S.A_smooth a).mdifferentiable.continuous
  have hC₂ := S.len_continuous fun a => (Slab.full_smooth S.A_smooth a).mdifferentiable.continuous
  have ha : S.slice 2 (S.len S.A) s ≤ a := slice_le_mixed S hC 2 s
  have hb : S.slice 2 (S.len (S.grad S.A)) s ≤ b := by
    refine le_trans (eLpNorm_mono_real fun x => ?_) (slice_le_mixed S hC₂ 2 s)
    rw [Real.norm_of_nonneg (S.len_nonneg _ _)]
    exact S.grad_le _ _
  have hab : a + b ≤ ENNReal.ofReal δ := h
  have ha' : a ≤ ENNReal.ofReal δ := le_self_add.trans hab
  have hb' : b ≤ ENNReal.ofReal δ := le_add_self.trans hab
  have h₄ := slice_square S P hQ hδ.1 s (hc s) (ha.trans ha') (hb.trans hb')
  have hj : Continuous (NormalLapse.leaf F s) := (P.leaf_smooth s.property).continuous
  have hn {T : X → ℝ} (hT : ∀ x, 0 ≤ T x) {f : S.M → ℝ} (hf : ∀ x, T x ≤ f (F (s,x)))
      (q : ℝ≥0∞) : norm q T ≤ S.slice q f s := by
    rw [← label_slice S P q f s]
    refine eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (hT x)]
    exact hf x
  have hk (q : ℝ≥0∞) : norm q (fun x => hg.tensorNorm (κ x)) ≤ S.slice q (S.len S.A) s :=
    hn (fun _ => Real.sqrt_nonneg _) (second_le S L) q
  have hsq (r : ℝ) (hr : 0 ≤ r) : S.slice 2 (fun p => r * S.len S.A p ^ 2) s ≤
      ENNReal.ofReal (r * (Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2)) := by
    have h₅ : S.slice 2 (fun p => r * S.len S.A p ^ 2) s =
        ENNReal.ofReal r * S.slice 2 (fun p => S.len S.A p ^ 2) s := by
      have := eLpNorm_const_smul r (fun z : S.Leaf S.zero => S.len S.A (S.X (s,z)) ^ 2) 2
        (S.μ S.zero)
      rw [Real.enorm_of_nonneg hr] at this
      exact this
    rw [h₅,ENNReal.ofReal_mul hr]
    exact mul_le_mul_right h₄ _
  have hadd {f₁ f₂ : S.M → ℝ} (h₁ : Continuous fun x => f₁ (F (s,x)))
      (h₂ : Continuous fun x => f₂ (F (s,x))) :
      S.slice 2 (fun p => f₁ p + f₂ p) s ≤ S.slice 2 f₁ s + S.slice 2 f₂ s := by
    rw [← label_slice S P,← label_slice S P,← label_slice S P]
    exact eLpNorm_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable (by norm_num)
  have hsc (r : ℝ) : Continuous fun x => r * S.len S.A (F (s,x)) ^ 2 :=
    continuous_const.mul ((hC.comp hj).pow 2)
  have h2 : 0 ≤ 2 * √2 := by positivity
  have hd : norm 2 (fun x => hg.tensorNorm (covariantDerivative c hg.toSmoothMetric κ x)) ≤
      b + ENNReal.ofReal (2 * √2 * Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2) := by
    refine (hn (fun _ => Real.sqrt_nonneg _) (derivative_le S L c) 2).trans
      ((hadd (f₂ := fun p => 2 * √2 * S.len S.A p ^ 2) (hC₁.comp hj) (hsc _)).trans
        (add_le_add hb ?_))
    refine (hsq _ h2).trans_eq (congrArg ENNReal.ofReal ?_)
    ring
  refine ⟨(hk 2).trans ha,?_,hd,fun hR => ?_⟩
  · refine (hk 6).trans ((slice_six S P S.A_smooth hQ s (hc s)
      ((ha.trans ha').trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right hb _))
  · have hr : norm 2 (fun x => hg.tensorNorm (hg.ricciJetTensor 0 x)) ≤
        ENNReal.ofReal δ + ENNReal.ofReal (1 * (Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2)) := by
      refine (hn (f := fun p => S.len S.R p + 1 * S.len S.A p ^ 2)
        (fun _ => Real.sqrt_nonneg _) (fun x => ?_) 2).trans
          ((hadd (f₂ := fun p => 1 * S.len S.A p ^ 2) (continuous_curvature S P s) (hsc _)).trans
            (add_le_add hR (hsq 1 zero_le_one)))
      have h₂ := S.len_nonneg S.R (F (s,x))
      refine (ricci_le S P s x).trans ?_
      linarith only [h₂]
    refine (add_le_add (add_le_add ((hk 2).trans ha) hd) hr).trans ?_
    rw [← add_assoc a b]
    refine (add_le_add (add_le_add hab le_rfl) le_rfl).trans ?_
    have hδ₂ : δ ^ 2 ≤ δ := by nlinarith only [hδ.1,hδ.2]
    have p₁ : 0 ≤ 2 * √2 * Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2 := by
      have := mul_nonneg h2 hK
      have := mul_nonneg this (sq_nonneg δ)
      linarith only [this]
    have p₂ : 0 ≤ 1 * (Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) * δ ^ 2) := by
      rw [one_mul]
      exact mul_nonneg hK (sq_nonneg δ)
    rw [← ENNReal.ofReal_add hδ.1 p₁,← ENNReal.ofReal_add hδ.1 p₂,
      ← ENNReal.ofReal_add (add_nonneg hδ.1 p₁) (add_nonneg hδ.1 p₂)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₅ : (2 * √2 + 1) * (Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ)) * δ ^ 2 ≤
        (2 * √2 + 1) * (Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ)) * δ :=
      mul_le_mul_of_nonneg_left hδ₂ (mul_nonneg (by positivity) hK)
    linarith only [h₅]

end Curvature.Strategy.NormalGraph
