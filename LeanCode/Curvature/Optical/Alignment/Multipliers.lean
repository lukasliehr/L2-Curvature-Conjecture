import Curvature.Optical.Alignment.CutEntries

/-!
# Localized multiplication in parallel components

Lemma `st:fd115-3:multipliers`. An entry b of the components of `ϑ_m B` in the frame of a face has
`‖b(t)‖_∞ + ‖∂_y b(t)‖_2 ≤ C M` at every time, and multiplication by b is bounded on the norm
`𝒳_∞` of lists. The tensor B is a smooth field of any fixed type on the face. The constants depend
only on K, Λ and the type. At `S = 0` the list norm is the Fourier sum of the slice.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere)
open AngularCutoff.Translated
open Massive.Multiplier (cost)
open Optical.NormalData (Sign)
open Planar.Bands (realFourier fixedRealFourier)
open Sharp (Cutoff)
open Sharp.Frame (Leaf Regular SlabField Word spatialGradient)
open Sobolev (axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

/-- The constant of the lemma for tensors with r slots. -/
def cutEntryCost (K Λ : ℝ) (r : ℕ) : ℝ := 1 + entryCost K (graphConstant K Λ) r

/-- `sup|B| + ‖∇̸B‖_{L²(dy)}` on one leaf. -/
def leafBound (L : Leaf K) {a b : ℕ} (B : R₂ → Tensor R₂ a b) : ℝ≥0∞ :=
  (⨆ y, ENNReal.ofReal ‖L.list B y‖) + eLpNorm (L.list (spatialGradient L.P B)) 2 volume

/-- `sup|B| + sup_t ‖∇̸B(t)‖_{L²(dy)}` on a face over `[0,S]`. -/
def slabBound (A : Planar.Geometry K S) {a b : ℕ} (B : SlabField a b) : ℝ≥0∞ :=
  (⨆ t ∈ Icc 0 S, ⨆ y, ENNReal.ofReal (A.magnitude B (t,y))) +
    ⨆ t ∈ Icc 0 S, eLpNorm (fun y => A.entries (fun z => spatialGradient (A.P z.1)
      (fun y => B (z.1,y)) z.2) (t,y)) 2 volume

theorem leaf_le_slab (A : Planar.Geometry K S) {a b : ℕ} (B : SlabField a b) {t : ℝ}
    (ht : t ∈ Icc 0 S) : leafBound (A.leaf t ht) (fun y => B (t,y)) ≤ slabBound A B :=
  add_le_add (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      ⨆ y, ENNReal.ofReal (A.magnitude B (t,y))) t ht)
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => eLpNorm (fun y => A.entries (fun z =>
      spatialGradient (A.P z.1) (fun y => B (z.1,y)) z.2) (t,y)) 2 volume) t ht)

/-- An entry of a list has a smaller gradient than the list. -/
theorem coordinate_gradient_le {ι : Type*} [Fintype ι] {f : R₂ → EuclideanSpace ℝ ι} {y : R₂}
    (hf : DifferentiableAt ℝ f y) (w : ι) :
    ‖classicalGradient (fun y => f y w) y‖ ≤ ‖classicalGradient f y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h : fderiv ℝ (fun y => f y w) y (axis j) = fderiv ℝ f y (axis j) w := by
    have he := ((EuclideanSpace.proj w : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp y
      hf.hasFDerivAt).fderiv
    exact congrArg (fun A : R₂ →L[ℝ] ℝ => A (axis j)) he
  change ‖fderiv ℝ (fun y => f y w) y (axis j)‖ ≤ ‖fderiv ℝ f y (axis j)‖
  rw [h]
  exact PiLp.norm_apply_le _ w

/-- The coefficient bound on one leaf, for each of the four cutoffs of the face. -/
theorem cut_entry (L : Leaf K) {X : ℝ → R₂ → Space} {J : ℝ → R₂ → ℝ} {x₀ : Space}
    {ϑ : ℕ → R₂ → ℝ} (H : GraphCutoffs K Λ S X J x₀ ϑ) {m : ℕ} (hm : m ≤ 3) {a b : ℕ}
    {B : R₂ → Tensor R₂ a b} (hB : Regular B) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : leafBound L B ≤ ENNReal.ofReal M) (w : Word (a+b)) :
    ContDiff ℝ ∞ (fun y => (L.list (fun y => ϑ m y • B y) y) w) ∧
    HasCompactSupport (fun y => (L.list (fun y => ϑ m y • B y) y) w) ∧
    eLpNorm (fun y => (L.list (fun y => ϑ m y • B y) y) w) ⊤ volume +
      eLpNorm (classicalGradient fun y => (L.list (fun y => ϑ m y • B y) y) w) 2 volume ≤
        ENNReal.ofReal (cutEntryCost K Λ (a+b) * M) := by
  let G := graphConstant K Λ
  have hf : ContDiff ℝ ∞ (L.list B) := (L.smooth_iff B).mp hB
  have he : L.list (fun y => ϑ m y • B y) = fun y => ϑ m y • L.list B y :=
    funext fun y => map_smul _ _ _
  have hg : ContDiff ℝ ∞ fun y => ϑ m y • L.list B y := (H.smooth m).smul hf
  have hG : 0 ≤ G := by
    have := H.derivatives m hm 0
    exact (by positivity : (0:ℝ) ≤ _).trans this
  -- the two finite suprema as real numbers
  let M₀ := (⨆ y, ENNReal.ofReal ‖L.list B y‖).toReal
  let M₁ := (eLpNorm (L.list (spatialGradient L.P B)) 2 volume).toReal
  have t₀ : (⨆ y, ENNReal.ofReal ‖L.list B y‖) ≠ ⊤ :=
    ((le_self_add.trans hM).trans_lt ENNReal.ofReal_lt_top).ne
  have t₁ : eLpNorm (L.list (spatialGradient L.P B)) 2 volume ≠ ⊤ :=
    ((le_add_self.trans hM).trans_lt ENNReal.ofReal_lt_top).ne
  have hs : M₀ + M₁ ≤ M := by
    rw [← ENNReal.toReal_add t₀ t₁]
    exact ENNReal.toReal_le_of_le_ofReal hM₀ hM
  have h₀ (y : R₂) : ‖L.list B y‖ ≤ M₀ := by
    have := ENNReal.toReal_mono t₀ (le_iSup (fun y => ENNReal.ofReal ‖L.list B y‖) y)
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this
  have hd (y : R₂) : |ϑ m y| ≤ 1 := abs_le.mpr ⟨by linarith [(H.range m y).1],(H.range m y).2⟩
  have hd₁ (y : R₂) : ‖fderiv ℝ (ϑ m) y‖ ≤ G := by
    have := H.derivatives m hm y
    linarith [abs_nonneg (ϑ m y),norm_nonneg (fderiv ℝ (fderiv ℝ (ϑ m)) y)]
  have h₁ := cut_gradient_bound L hB (H.smooth m) hG ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hd hd₁ (H.area m hm) h₀ (ENNReal.ofReal_toReal t₁).ge
  have h₂ : eLpNorm (fun y => (ϑ m y • L.list B y) w) ⊤ volume ≤ ENNReal.ofReal M₀ := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun y => ?_)
    change ‖(ϑ m y • L.list B y) w‖ₑ ≤ _
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le _ w).trans ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd y)).trans (h₀ y)
  have h₃ : eLpNorm (classicalGradient fun y => (ϑ m y • L.list B y) w) 2 volume ≤
      ENNReal.ofReal (entryCost K G (a+b) * (M₀+M₁)) :=
    (eLpNorm_mono fun y => coordinate_gradient_le (hg.differentiable (by simp) y) w).trans h₁
  have hc : 0 ≤ entryCost K G (a+b) := entryCost_nonneg L.P.pos.le hG _
  have h₄ : (0:ℝ) ≤ M₁ := ENNReal.toReal_nonneg
  have h₅ : (0:ℝ) ≤ M₀ := ENNReal.toReal_nonneg
  rw [he]
  refine ⟨(contDiff_piLp 2).mp hg w,?_,?_⟩
  · refine (H.compact m).mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    intro h
    refine hy ?_
    change (ϑ m y • L.list B y) w = 0
    rw [h,zero_smul,PiLp.zero_apply]
  · refine (add_le_add h₂ h₃).trans ?_
    rw [← ENNReal.ofReal_add h₅ (mul_nonneg hc (add_nonneg h₅ h₄))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₆ := mul_le_mul_of_nonneg_left hs hc
    change _ ≤ (1 + entryCost K G (a+b)) * M
    linarith

/-- The two bounds of the lemma on a slab. The list may have any finite length, and neither its
measurability nor the finiteness of its norm is needed. -/
theorem SlabData.multipliers {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign)
    (θ : Sphere) (c : ℝ) (x₀ : Space) {m : ℕ} (hm : m ≤ 3) {a b : ℕ} {B : SlabField a b}
    (hB : Sharp.Frame.Smooth S B) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : slabBound (D.planar σ θ c).A B ≤ ENNReal.ofReal M) (w : Word (a+b)) :
    let f : ℝ × R₂ → ℝ := fun z =>
      (D.planar σ θ c).A.entries (fun z => D.cutoff σ θ c x₀ m z.2 • B z) z w
    (∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (fun y => f (t,y)) ∧ HasCompactSupport (fun y => f (t,y)) ∧
      eLpNorm (fun y => f (t,y)) ⊤ volume +
        eLpNorm (classicalGradient fun y => f (t,y)) 2 volume ≤
          ENNReal.ofReal (cutEntryCost K Λ (a+b) * M)) ∧
    ∀ (C : Cutoff) {ι : Type} [Fintype ι] {h : ℝ × R₂ → EuclideanSpace ℝ ι},
      (∀ᵐ t ∂Sharp.time S, MemLp (fun y => h (t,y)) 2 volume) →
        realFourier C ⊤ S (fun z => f z • h z) ≤
          ENNReal.ofReal cost * ENNReal.ofReal (cutEntryCost K Λ (a+b) * M) *
            realFourier C ⊤ S h := by
  intro f
  have h₁ : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (fun y => f (t,y)) ∧
      HasCompactSupport (fun y => f (t,y)) ∧ eLpNorm (fun y => f (t,y)) ⊤ volume +
        eLpNorm (classicalGradient fun y => f (t,y)) 2 volume ≤
          ENNReal.ofReal (cutEntryCost K Λ (a+b) * M) := fun t ht =>
    cut_entry ((D.planar σ θ c).A.leaf t ht) ((D.transported_face σ θ c).2.2.2.2.2.2 x₀).1 hm
      (fun I J => contDiffOn_univ.mp ((hB I J).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hx => ⟨ht,hx⟩)) hM₀ ((leaf_le_slab _ B ht).trans hM) w
  exact ⟨h₁,fun C _ _ _ hh => blocks_multiply C
    (fun t ht => (h₁ t ht).1.of_le (by exact_mod_cast le_top)) (fun t ht => (h₁ t ht).2.2) hh⟩

/-- The two bounds of the lemma at `S = 0`. -/
theorem CapData.multipliers (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (x₀ : Space)
    {m : ℕ} (hm : m ≤ 3) {a b : ℕ} {B : R₂ → Tensor R₂ a b} (hB : Regular B) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : leafBound (D.leaf σ θ c) B ≤ ENNReal.ofReal M) (w : Word (a+b)) :
    let f : R₂ → ℝ := fun y =>
      (D.leaf σ θ c).list (fun y => D.cutoff σ θ c x₀ m y • B y) y w
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      eLpNorm f ⊤ volume + eLpNorm (classicalGradient f) 2 volume ≤
        ENNReal.ofReal (cutEntryCost K Λ (a+b) * M)) ∧
    ∀ (C : Cutoff) {ι : Type} [Fintype ι] {h : R₂ → EuclideanSpace ℝ ι}
      (hh : MemLp h 2 volume), ∃ hf : MemLp (fun y => f y • h y) 2 volume,
        fixedRealFourier C (hf.toLp _) ≤
          ENNReal.ofReal cost * ENNReal.ofReal (cutEntryCost K Λ (a+b) * M) *
            fixedRealFourier C (hh.toLp h) := by
  intro f
  have h₁ := cut_entry (D.leaf σ θ c) ((D.initial_face σ θ c).2.2.2 x₀).1 hm hB hM₀ hM w
  have hs : ContDiff ℝ 1 f := h₁.1.of_le (by exact_mod_cast le_top)
  refine ⟨h₁,fun C _ _ h hh => ?_⟩
  have hf := multiply_mem (multiplier_mem hs h₁.2.2).1 hh
  refine ⟨hf,fixed_multiply C hs h₁.2.2 ?_⟩
  filter_upwards [hf.coeFn_toLp,hh.coeFn_toLp] with y h₂ h₃
  rw [h₂,h₃]

end Curvature.Optical.Alignment
