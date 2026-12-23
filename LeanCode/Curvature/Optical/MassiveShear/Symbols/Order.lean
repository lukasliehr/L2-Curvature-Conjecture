import Curvature.Exterior.SymbolJets.Calculus
import Curvature.Optical.JetDifference
import Curvature.Sharp.Frame.Basic

/-!
# Cartesian arrays of a given order

For `st:fd116-1:coefficients`. An array `H(x,θ)` has order `s` if every derivative with `j` spatial
slots is `O(⟨x⟩^{-s-j})`, uniformly in a parameter and in a compact set of angles. This is the
uniform bound `O(⟨x⟩^{-s})` for the joint jets after dilating the spatial variable about `x` by
`⟨x⟩`, so products, substitutions and differences follow from the ordinary jet calculus.
-/

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open JetProducts (jet)
open Sharp (X)

/-- The weight `⟨x⟩ = (1+|x|²)^{1/2}`. -/
def weight {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ := √(1 + ‖x‖^2)

section Weight

variable {E : Type*} [NormedAddCommGroup E] (x : E)

theorem one_le_weight : 1 ≤ weight x := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem weight_pos : 0 < weight x := zero_lt_one.trans_le (one_le_weight x)

theorem norm_le_weight : ‖x‖ ≤ weight x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem weight_le : weight x ≤ 1 + ‖x‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg x]⟩

theorem weight_rpow_pos (s : ℝ) : 0 < weight x ^ s := Real.rpow_pos_of_pos (weight_pos x) s

theorem weight_anti {s s' : ℝ} (h : s' ≤ s) : weight x ^ (-s) ≤ weight x ^ (-s') :=
  Real.rpow_le_rpow_of_exponent_le (one_le_weight x) (neg_le_neg h)

theorem weight_mul (s s' : ℝ) : weight x ^ (-s) * weight x ^ (-s') = weight x ^ (-(s+s')) := by
  rw [← Real.rpow_add (weight_pos x),neg_add]

end Weight

/-- The angles: an open coordinate domain and a compact subset. -/
structure Window where
  W : Set X
  K : Set X
  isOpen : IsOpen W
  compact : IsCompact K
  subset : K ⊆ W

/-- The dilation of the spatial variable about `x` by the weight. -/
def zoom (x : Space) (q : Space × X) : Space × X := (x + weight x • q.1,q.2)

theorem zoom_zero (x : Space) (θ : X) : zoom x (0,θ) = (x,θ) := by
  rw [zoom,smul_zero,add_zero]

theorem zoom_smooth (x : Space) : ContDiff ℝ ∞ (zoom x) :=
  (contDiff_const.add (contDiff_fst.const_smul (weight x))).prodMk contDiff_snd

/-- The differential of the dilation. -/
def zoomL (x : Space) : (Space × X) →L[ℝ] Space × X :=
  (weight x • ContinuousLinearMap.fst ℝ Space X).prod (ContinuousLinearMap.snd ℝ Space X)

theorem zoom_deriv (x : Space) (q : Space × X) : HasFDerivAt (zoom x) (zoomL x) q :=
  ((hasFDerivAt_fst.const_smul (weight x)).const_add x).prodMk hasFDerivAt_snd

variable {ι : Type*} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Window} {s s' : ℝ}

/-- An array of order `s`, uniformly in the parameter and in the compact set of angles. -/
structure Order (Ω : Window) (s : ℝ) (u : ι → Space × X → F) : Prop where
  smooth : ∀ τ x, ∀ θ ∈ Ω.W, ContDiffAt ℝ ∞ (u τ) (x,θ)
  bound : ∀ m : ℕ, ∃ C : ℝ, ∀ τ x, ∀ θ ∈ Ω.K, jet m (u τ ∘ zoom x) (0,θ) ≤ C * weight x ^ (-s)

/-- Jets under a continuous linear map. -/
theorem jet_post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : F →L[ℝ] G) {u : E → F}
    {x : E} (hu : ContDiffAt ℝ ∞ u x) (m : ℕ) : jet m (fun y => L (u y)) x ≤ ‖L‖ * jet m u x :=
  JetProducts.jet_le fun k hk => (L.norm_iteratedFDeriv_comp_left hu
    (Graph.JetBound.finite k)).trans
      (mul_le_mul_of_nonneg_left (JetProducts.term hk) (norm_nonneg L))

namespace Order

variable {u u' : ι → Space × X → F} {v : ι → Space × X → G}

/-- The dilated arrays are smooth. -/
theorem zoomed (hu : ∀ τ x, ∀ θ ∈ Ω.W, ContDiffAt ℝ ∞ (u τ) (x,θ)) (τ : ι) (x : Space) {θ : X}
    (hθ : θ ∈ Ω.W) : ContDiffAt ℝ ∞ (u τ ∘ zoom x) (0,θ) :=
  ContDiffAt.comp (0,θ) (by rw [zoom_zero]; exact hu τ x θ hθ) (zoom_smooth x).contDiffAt

/-- A bound with a nonnegative constant. -/
theorem const (h : Order Ω s u) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ x, ∀ θ ∈ Ω.K,
    jet m (u τ ∘ zoom x) (0,θ) ≤ C * weight x ^ (-s) := by
  obtain ⟨C,hC⟩ := h.bound m
  exact ⟨max C 0,le_max_right _ _,fun τ x θ hθ => (hC τ x θ hθ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_rpow_pos x _).le)⟩

theorem mono (h : Order Ω s u) (hs : s' ≤ s) : Order Ω s' u :=
  ⟨h.smooth,fun m => (h.const m).imp fun _ hC τ x θ hθ => (hC.2 τ x θ hθ).trans
    (mul_le_mul_of_nonneg_left (weight_anti x hs) hC.1)⟩

/-- The order depends only on the values at the angles of the window. -/
theorem congr (h : Order Ω s u) (he : ∀ τ x, ∀ θ ∈ Ω.W, u' τ (x,θ) = u τ (x,θ)) :
    Order Ω s u' := by
  have hn {θ : X} (hθ : θ ∈ Ω.W) (y : Space) : ∀ᶠ q : Space × X in 𝓝 (y,θ), q.2 ∈ Ω.W :=
    continuous_snd.continuousAt.eventually_mem (Ω.isOpen.mem_nhds hθ)
  constructor
  · intro τ x θ hθ
    have h₁ : u' τ =ᶠ[𝓝 (x,θ)] u τ := (hn hθ x).mono fun q hq => he τ q.1 q.2 hq
    exact (h.smooth τ x θ hθ).congr_of_eventuallyEq h₁
  · intro m
    obtain ⟨C,hC⟩ := h.bound m
    refine ⟨C,fun τ x θ hθ => ?_⟩
    have h₁ : u' τ ∘ zoom x =ᶠ[𝓝 (0,θ)] u τ ∘ zoom x :=
      (hn (Ω.subset hθ) 0).mono fun q hq => he τ _ q.2 hq
    rw [JetProducts.congr h₁ m]
    exact hC τ x θ hθ

/-- Pointwise values. -/
theorem value (h : Order Ω s u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ x, ∀ θ ∈ Ω.K,
    ‖u τ (x,θ)‖ ≤ C * weight x ^ (-s) := by
  obtain ⟨C,h₀,hC⟩ := h.const 0
  refine ⟨C,h₀,fun τ x θ hθ => ?_⟩
  have h₁ := (JetProducts.value (m := 0) (u := u τ ∘ zoom x) (x := (0,θ))).trans (hC τ x θ hθ)
  rwa [Function.comp_apply,zoom_zero] at h₁

/-- A continuous linear map preserves the order. -/
theorem post (L : F →L[ℝ] G) (h : Order Ω s u) : Order Ω s fun τ q => L (u τ q) := by
  refine ⟨fun τ x θ hθ => L.contDiff.contDiffAt.comp _ (h.smooth τ x θ hθ),fun m => ?_⟩
  obtain ⟨C,-,hC⟩ := h.const m
  refine ⟨‖L‖ * C,fun τ x θ hθ => ?_⟩
  rw [mul_assoc]
  exact (jet_post L (zoomed h.smooth τ x (Ω.subset hθ)) m).trans
    (mul_le_mul_of_nonneg_left (hC τ x θ hθ) (norm_nonneg L))

/-- Orders add under products. -/
theorem bilinear (Q : F →L[ℝ] G →L[ℝ] H) (hu : Order Ω s u) (hv : Order Ω s' v) :
    Order Ω (s+s') fun τ q => Q (u τ q) (v τ q) := by
  refine ⟨fun τ x θ hθ => (Q.contDiff.contDiffAt.comp _ (hu.smooth τ x θ hθ)).clm_apply
    (hv.smooth τ x θ hθ),fun m => ?_⟩
  obtain ⟨C,h₀,hC⟩ := hu.const m
  obtain ⟨C',h₀',hC'⟩ := hv.const m
  refine ⟨2^m * ‖Q‖ * C * C',fun τ x θ hθ => ?_⟩
  refine (JetProducts.bilinear Q (zoomed hu.smooth τ x (Ω.subset hθ))
    (zoomed hv.smooth τ x (Ω.subset hθ)) m).trans ?_
  have h₁ := hC τ x θ hθ
  have h₂ := hC' τ x θ hθ
  have h₃ : 0 ≤ C * weight x ^ (-s) := mul_nonneg h₀ (weight_rpow_pos x _).le
  calc 2^m * ‖Q‖ * jet m (u τ ∘ zoom x) (0,θ) * jet m (v τ ∘ zoom x) (0,θ)
      ≤ 2^m * ‖Q‖ * (C * weight x ^ (-s)) * (C' * weight x ^ (-s')) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ JetProducts.nonneg
          (by positivity)
    _ = 2^m * ‖Q‖ * C * C' * (weight x ^ (-s) * weight x ^ (-s')) := by ring
    _ = _ := by rw [weight_mul]

theorem add (hu : Order Ω s u) (hv : Order Ω s u') : Order Ω s fun τ q => u τ q + u' τ q := by
  refine ⟨fun τ x θ hθ => (hu.smooth τ x θ hθ).add (hv.smooth τ x θ hθ),fun m => ?_⟩
  obtain ⟨C,hC⟩ := hu.bound m
  obtain ⟨C',hC'⟩ := hv.bound m
  refine ⟨C + C',fun τ x θ hθ => ?_⟩
  have h := JetProducts.add (zoomed hu.smooth τ x (Ω.subset hθ))
    (zoomed hv.smooth τ x (Ω.subset hθ)) m
  rw [add_mul]
  exact h.trans (add_le_add (hC τ x θ hθ) (hC' τ x θ hθ))

theorem neg (hu : Order Ω s u) : Order Ω s fun τ q => -u τ q :=
  hu.post (-ContinuousLinearMap.id ℝ F)

theorem sub (hu : Order Ω s u) (hv : Order Ω s u') : Order Ω s fun τ q => u τ q - u' τ q := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem const_smul (c : ℝ) (hu : Order Ω s u) : Order Ω s fun τ q => c • u τ q :=
  hu.post (c • ContinuousLinearMap.id ℝ F)

theorem zero : Order Ω s fun (_ : ι) (_ : Space × X) => (0 : F) :=
  ⟨fun _ _ _ _ => contDiffAt_const,fun m => ⟨0,fun τ x θ hθ => by
    refine JetProducts.jet_le fun k _ => ?_
    rw [zero_mul,show (fun _ : Space × X => (0:F)) ∘ zoom x = fun _ => 0 from rfl,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]⟩⟩

theorem sum {κ : Type*} (t : Finset κ) {f : κ → ι → Space × X → F}
    (hf : ∀ i ∈ t, Order Ω s (f i)) : Order Ω s fun τ q => ∑ i ∈ t, f i τ q := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Pairs of arrays. -/
theorem prodMk (hu : Order Ω s u) (hv : Order Ω s v) : Order Ω s fun τ q => (u τ q,v τ q) :=
  ((hu.post (ContinuousLinearMap.inl ℝ F G)).add (hv.post (ContinuousLinearMap.inr ℝ F G))).congr
    fun τ x θ _ => by simp

/-- A smooth function of the angle has order zero. -/
theorem angle {f : X → F} (hf : ContDiffOn ℝ ∞ f Ω.W) :
    Order Ω 0 fun (_ : ι) (q : Space × X) => f q.2 := by
  have hs : ContDiffOn ℝ ∞ (fun q : Space × X => f q.2) (univ ×ˢ Ω.W) :=
    hf.comp contDiffOn_snd fun q hq => hq.2
  have ho := (isOpen_univ (X := Space)).prod Ω.isOpen
  refine ⟨fun _ x θ hθ => hs.contDiffAt (ho.mem_nhds ⟨mem_univ _,hθ⟩),fun m => ?_⟩
  obtain ⟨B,-,hB⟩ := JetProducts.compact ho
    ((isCompact_singleton (x := (0 : Space))).prod Ω.compact)
    (fun q hq => ⟨mem_univ _,Ω.subset hq.2⟩) hs m
  refine ⟨B,fun _ x θ hθ => ?_⟩
  rw [neg_zero,Real.rpow_zero,mul_one]
  exact hB (0,θ) ⟨rfl,hθ⟩

theorem constant (c : F) : Order Ω 0 fun (_ : ι) (_ : Space × X) => c :=
  angle (f := fun _ => c) contDiffOn_const

/-- A smooth function of an array of order zero with values in a compact subset of the domain. -/
theorem comp {f : F → G} {O C : Set F} (hO : IsOpen O) (hc : IsCompact C) (hs : C ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hu : Order Ω 0 u) (hm : ∀ τ x, ∀ θ ∈ Ω.W, u τ (x,θ) ∈ C) :
    Order Ω 0 fun τ q => f (u τ q) := by
  have hf' (τ : ι) (x : Space) {θ : X} (hθ : θ ∈ Ω.W) : ContDiffAt ℝ ∞ f (u τ (x,θ)) :=
    hf.contDiffAt (hO.mem_nhds (hs (hm τ x θ hθ)))
  refine ⟨fun τ x θ hθ => (hf' τ x hθ).comp _ (hu.smooth τ x θ hθ),fun m => ?_⟩
  obtain ⟨B,hB,hb⟩ := JetProducts.compact hO hc hs hf m
  obtain ⟨D,h₀,hD⟩ := hu.const m
  refine ⟨JetProducts.C m * (max 1 D)^m * B,fun τ x θ hθ => ?_⟩
  have h₁ := hD τ x θ hθ
  rw [neg_zero,Real.rpow_zero,mul_one] at h₁ ⊢
  exact JetProducts.composition (f := f)
    (by rw [zoom_zero]; exact hf' τ x (Ω.subset hθ))
    (zoomed hu.smooth τ x (Ω.subset hθ)) (le_max_left _ _) (h₁.trans (le_max_right _ _))
    (by rw [zoom_zero]; exact hb _ (hm τ x θ (Ω.subset hθ)))

/-- A perturbation of the argument by an array of order `s` changes a smooth function by an array
of order `s`. -/
theorem comp_sub {f : F → G} {O C : Set F} (hO : IsOpen O) (hc : IsCompact C) (hs : C ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hu : Order Ω 0 u) (hu' : Order Ω 0 u')
    (hm : ∀ τ x, ∀ θ ∈ Ω.W, u τ (x,θ) ∈ C) (hm' : ∀ τ x, ∀ θ ∈ Ω.W, u' τ (x,θ) ∈ C)
    (hd : Order Ω s fun τ q => u τ q - u' τ q) :
    Order Ω s fun τ q => f (u τ q) - f (u' τ q) := by
  refine ⟨fun τ x θ hθ => ((comp hO hc hs hf hu hm).smooth τ x θ hθ).sub
    ((comp hO hc hs hf hu' hm').smooth τ x θ hθ),fun m => ?_⟩
  obtain ⟨D,-,hD⟩ := hu.const m
  obtain ⟨D',-,hD'⟩ := hu'.const m
  obtain ⟨A,hA,ha⟩ := JetProducts.difference hO hc hs hf m
    (le_max_left 1 (max D D') : 1 ≤ max 1 (max D D'))
  obtain ⟨C',h₀,hC'⟩ := hd.const m
  refine ⟨A * C',fun τ x θ hθ => ?_⟩
  have h₁ := hD τ x θ hθ
  have h₂ := hD' τ x θ hθ
  rw [neg_zero,Real.rpow_zero,mul_one] at h₁ h₂
  have he : (u τ ∘ zoom x) (0,θ) = u τ (x,θ) := congrArg (u τ) (zoom_zero x θ)
  have he' : (u' τ ∘ zoom x) (0,θ) = u' τ (x,θ) := congrArg (u' τ) (zoom_zero x θ)
  have h := ha (zoomed hu.smooth τ x (Ω.subset hθ)) (zoomed hu'.smooth τ x (Ω.subset hθ))
    (he ▸ hm τ x θ (Ω.subset hθ)) (he' ▸ hm' τ x θ (Ω.subset hθ))
    (h₁.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (h₂.trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC' τ x θ hθ) (zero_le_one.trans hA)

/-- The position has order `-1`. -/
theorem position : Order Ω (-1) fun (_ : ι) (q : Space × X) => q.1 := by
  refine ⟨fun _ _ _ _ => contDiffAt_fst,fun m => ⟨2,fun _ x θ _ => ?_⟩⟩
  have hw := weight_pos x
  let A : (Space × X) →L[ℝ] Space := weight x • ContinuousLinearMap.fst ℝ Space X
  have h := JetProducts.add (u := fun _ : Space × X => x) (v := fun q => A q) (x := (0,θ))
    contDiffAt_const A.contDiff.contDiffAt m
  rw [Exterior.SymbolJets.constant] at h
  refine h.trans ?_
  have h₁ := Exterior.SymbolJets.linear m A (0,θ)
  have h₂ : A (0,θ) = 0 := by
    change weight x • (0 : Space) = 0
    exact smul_zero _
  have h₃ : ‖A‖ ≤ weight x := A.opNorm_le_bound hw.le fun q => by
    change ‖weight x • q.1‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hw.le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le q) hw.le
  rw [h₂,norm_zero,max_eq_right (norm_nonneg _)] at h₁
  rw [neg_neg,Real.rpow_one]
  linarith [norm_le_weight x]

end Order
end Curvature.Optical.MassiveShear
