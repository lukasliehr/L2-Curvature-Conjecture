import Curvature.Aggregation.PrefixHeat.RoundProducts
import Curvature.Aggregation.Prepared.FirstJets
import Curvature.Alignment.MatrixRoots
import Curvature.Exterior.SymbolJets.Inputs
import Curvature.Optical.MassiveShear.Prefix.Exterior

/-!
# Derivatives of the exterior metric matrices and normals

For step 2 of `st:fd147-3:exterior`. Bounds of all partial derivatives of `g_t` through a fixed
order bound the derivatives of `g_t⁻¹` and `g_t^{-1/2}`, since the matrices lie in the interval
`[Λ⁻¹I₃,ΛI₃]`. The components `-b⟪p,g_t^{-1/2}e_i⟫` of the normal are products of these fields, for
the spatial derivatives and for the round covariant ones.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PrefixHeat

open Alignment.MatrixRoots (cone interval inverse invRoot interval_bounds inverse_smooth
  invRoot_eq invRoot_smooth isOpen_cone subset_cone)
open Angular (Space Sphere)
open Einstein (Mat Sym)
open Exterior.RoundJets (angular length)
open Exterior.SymbolJets (constant post symPart symPart_eq symPart_le)
open Initial.CapArea (Frame)
open Mixed (derivs derivs_axis)
open Optical.JetProducts (C bilinear composition jet jet_le one_le term)
open Sobolev (MultiIndex axis)
open Weighted (degree)
open Weighted.TensorChange (Comparable)

section Partials

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Space → V} {x : Space} {m : ℕ}
    {M : ℝ}

/-- The partial derivatives through order `m` control the full derivatives. -/
theorem jet_le_partials (hf : ContDiff ℝ ∞ f) (hM : 0 ≤ M)
    (h : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ m → ‖derivs axis γ f x‖ ≤ M) : jet m f x ≤ 2^m * M := by
  refine jet_le fun r hr => ?_
  have h1 := Optical.Buffer.cartesianPartials_le (r := r) isOpen_univ hf.contDiffOn (mem_univ x)
    hM fun γ hγ => by
      have h2 := h γ (hγ.le.trans hr)
      rwa [derivs_axis] at h2
  refine (Optical.MassiveShear.Prefix.opNorm_le_axes _).trans (h1.trans ?_)
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Real.sqrt_nonneg 3) h3 r).trans
    (pow_le_pow_right₀ one_le_two hr)) hM

theorem partial_le_jet (hf : ContDiff ℝ ∞ f) (γ : MultiIndex 3) (hγ : ∑ i, γ i ≤ m) :
    ‖derivs axis γ f x‖ ≤ jet m f x := by
  rw [derivs_axis]
  exact (Exterior.RoundJets.cartesian_bound isOpen_univ hf.contDiffOn (mem_univ x) γ).trans
    (Optical.JetProducts.mono hγ)

theorem jet_add_le {g : Space → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : Space) :
    jet m (fun y => f y + g y) x ≤ jet m f x + jet m g x := by
  refine jet_le fun r hr => ?_
  have h : iteratedFDeriv ℝ r (fun y => f y + g y) x =
      iteratedFDeriv ℝ r f x + iteratedFDeriv ℝ r g x :=
    iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (term hr) (term hr))

end Partials

section Matrices

/-- The inverse and the inverse square root have bounded derivatives on the compact interval. -/
theorem exists_root_jets (m : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ G ∈ interval 3 Λ⁻¹ Λ, jet m (inverse (n := 3)) G ≤ B ∧ jet m (invRoot (n := 3)) G ≤ B := by
  have hm : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  choose B h0 hB using interval_bounds 3 hm ((inv_le_one_of_one_le₀ hΛ).trans hΛ)
  refine ⟨∑ j ∈ Finset.range (m+1), B j,Finset.sum_nonneg fun j _ => h0 j,fun G hG => ?_⟩
  have hc := subset_cone 3 hm hG
  have h (j : ℕ) (hj : j ≤ m) : B j ≤ ∑ j ∈ Finset.range (m+1), B j :=
    Finset.single_le_sum (f := B) (fun j _ => h0 j) (Finset.mem_range.mpr (by omega))
  constructor <;> refine jet_le fun j hj => ?_
  · have h1 := (hB j G hG).2.2.1
    rw [iteratedFDerivWithin_of_isOpen _ (isOpen_cone 3) hc] at h1
    exact h1.trans (h j hj)
  · have h1 := (hB j G hG).2.1
    rw [iteratedFDerivWithin_of_isOpen _ (isOpen_cone 3) hc] at h1
    exact h1.trans (h j hj)

/-- The derivatives of `g⁻¹` and `g^{-1/2}` are controlled by those of `g`. -/
theorem exists_matrix_jets (m : ℕ) {Λ L : ℝ} (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {g : Space → Mat 3}, ContDiff ℝ ∞ g → (∀ y, (g y).IsSymm) →
      (∀ y, Comparable (g y) Λ⁻¹ Λ) →
        (ContDiff ℝ ∞ (fun y => (g y)⁻¹) ∧ ContDiff ℝ ∞ fun y => Initial.Continuity.invRoot (g y)) ∧
        ∀ x, jet m g x ≤ L → jet m (fun y => (g y)⁻¹) x ≤ B ∧
          jet m (fun y => Initial.Continuity.invRoot (g y)) x ≤ B := by
  obtain ⟨B,h0,hB⟩ := exists_root_jets m hΛ
  have hC : 0 ≤ C m * L^m := mul_nonneg (zero_le_one.trans (one_le m))
    (pow_nonneg (zero_le_one.trans hL) m)
  refine ⟨C m * L^m * B,mul_nonneg hC h0,fun {g} hg hs hc => ?_⟩
  have hi (y : Space) : symPart (g y) ∈ interval 3 Λ⁻¹ Λ := fun v => by
    rw [symPart_eq (hs y)]
    exact hc y v
  have hk (y : Space) : symPart (g y) ∈ cone 3 :=
    subset_cone 3 (inv_pos.mpr (zero_lt_one.trans_le hΛ)) (hi y)
  have h1 : (fun y => (g y)⁻¹) = inverse (n := 3) ∘ (symPart ∘ g) := funext fun y => by
    change _ = (symPart (g y)).val⁻¹
    rw [symPart_eq (hs y)]
  have h2 : (fun y => Initial.Continuity.invRoot (g y)) = invRoot (n := 3) ∘ (symPart ∘ g) :=
    funext fun y => by
      change _ = invRoot (symPart (g y))
      rw [invRoot_eq (hk y),symPart_eq (hs y)]
      rfl
  have hu : ContDiff ℝ ∞ (symPart ∘ g) := symPart.contDiff.comp hg
  have h3 (y : Space) : ContDiffAt ℝ ∞ (inverse (n := 3)) (symPart (g y)) :=
    (inverse_smooth 3).contDiffAt ((isOpen_cone 3).mem_nhds (hk y))
  have h4 (y : Space) : ContDiffAt ℝ ∞ (invRoot (n := 3)) (symPart (g y)) :=
    (invRoot_smooth 3).contDiffAt ((isOpen_cone 3).mem_nhds (hk y))
  rw [h1,h2]
  refine ⟨⟨contDiff_iff_contDiffAt.mpr fun y => (h3 y).comp y hu.contDiffAt,
    contDiff_iff_contDiffAt.mpr fun y => (h4 y).comp y hu.contDiffAt⟩,fun x hx => ?_⟩
  have hj : jet m (symPart ∘ g) x ≤ L := (post symPart symPart_le hg.contDiffAt m).trans hx
  exact ⟨composition (h3 x) hu.contDiffAt hL hj (hB _ (hi x)).1,
    composition (h4 x) hu.contDiffAt hL hj (hB _ (hi x)).2⟩

end Matrices

section Normal

set_option backward.isDefEq.respectTransparency false

/-- The components `⟪p,Ae_i⟫` of a covector. -/
def components : Mat 3 →L[ℝ] Space →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun p => WithLp.toLp 2 fun i => ⟪p,euclideanOperator A (axis i)⟫
          map_add' := fun p q => by
            ext i
            exact inner_add_left _ _ _
          map_smul' := fun c p => by
            ext i
            exact real_inner_smul_left _ _ _ }
      map_add' := fun A B => by
        ext p i
        change ⟪p,euclideanOperator (A+B) (axis i)⟫ = ⟪p,euclideanOperator A (axis i)⟫ +
          ⟪p,euclideanOperator B (axis i)⟫
        rw [← inner_add_right,euclideanOperator_apply,euclideanOperator_apply,
          euclideanOperator_apply,Matrix.add_mulVec]
        rfl
      map_smul' := fun c A => by
        ext p i
        change ⟪p,euclideanOperator (c • A) (axis i)⟫ = c * ⟪p,euclideanOperator A (axis i)⟫
        rw [← real_inner_smul_right,euclideanOperator_apply,euclideanOperator_apply,
          Matrix.smul_mulVec]
        rfl }

theorem components_apply (A : Mat 3) (p : Space) (i : Fin 3) :
    components A p i = ⟪p,euclideanOperator A (axis i)⟫ := rfl

/-- The list `-b⟪p,Ae_i⟫`, which is `-bG^{1/2}p` for `A = g_t^{-1/2}`. -/
def normalForm (A : Mat 3) (b : ℝ) (p : Space) : EuclideanSpace ℝ (Fin 3) := -(b • components A p)

variable {A : Space → Mat 3} {b : Space → ℝ} {p : Space → Space}

theorem normalForm_smooth (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun y => normalForm (A y) (b y) (p y) :=
  (hb.smul ((components.contDiff.comp hA).clm_apply hp)).neg

/-- The spatial derivatives of the components of the normal. -/
theorem normalForm_jet (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p) (m : ℕ)
    (x : Space) : jet m (fun y => normalForm (A y) (b y) (p y)) x ≤
      2^m * jet m b x * (2^m * ‖components‖ * jet m A x * jet m p x) := by
  let Q : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    -(ContinuousLinearMap.lsmul ℝ ℝ)
  have hQ : ‖Q‖ ≤ 1 := (norm_neg (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).trans_le
      ContinuousLinearMap.opNorm_lsmul_le
  have h1 := bilinear components hA.contDiffAt hp.contDiffAt (x := x) m
  have hc : ContDiff ℝ ∞ fun y => components (A y) (p y) :=
    (components.contDiff.comp hA).clm_apply hp
  have h2 := bilinear Q hb.contDiffAt hc.contDiffAt (x := x) m
  have h3 : 0 ≤ jet m b x := Optical.JetProducts.nonneg
  have h4 : 0 ≤ jet m (fun y => components (A y) (p y)) x := Optical.JetProducts.nonneg
  calc jet m (fun y => normalForm (A y) (b y) (p y)) x
      ≤ 2^m * ‖Q‖ * jet m b x * jet m (fun y => components (A y) (p y)) x := h2
    _ ≤ 2^m * 1 * jet m b x * (2^m * ‖components‖ * jet m A x * jet m p x) := by gcongr
    _ = _ := by rw [mul_one]

/-- The round covariant derivatives of the components of the normal. -/
theorem normalForm_length (A : Mat 3) {f : Sphere → ℝ} {g : Sphere → Space}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ g) {θ : Sphere}
    (e : Frame θ) {k : ℕ} {M M' : ℝ} (h : ∀ j ≤ k, length e (angular f j θ.val) ≤ M)
    (h' : ∀ j ≤ k, length e (angular g j θ.val) ≤ M') :
    length e (angular (fun ν => normalForm A (f ν) (g ν)) k θ.val) ≤
      4^k * (‖components‖ * ‖A‖ * M * M') := by
  have h0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (h 0 (Nat.zero_le k))
  have h0' : 0 ≤ M' := (Real.sqrt_nonneg _).trans (h' 0 (Nat.zero_le k))
  let Q : ℝ →L[ℝ] Space →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.toSpanSingleton ℝ (-(components A))
  have hQ : ‖Q‖ ≤ ‖components‖ * ‖A‖ := by
    rw [ContinuousLinearMap.norm_toSpanSingleton,norm_neg]
    exact components.le_opNorm A
  have he : (fun ν => normalForm A (f ν) (g ν)) = fun ν => Q (f ν) (g ν) := funext fun ν => by
    change -(f ν • components A (g ν)) = (f ν • -(components A)) (g ν)
    rw [smul_apply,neg_apply,smul_neg]
  rw [he]
  refine (product_length Q hf hg e h h').trans ?_
  gcongr

end Normal

end Curvature.Aggregation.PrefixHeat
