import Curvature.ProductSlab.Completed.FaceLimit
import Curvature.ProductSlab.Completed.PathSizes

/-!
# The face norms of smooth waves as norms of derivative arrays

For `st:restart:completed-wave:evolution`. For a smooth function on the closed strip the lengths
`|∇_Pf|`, `|ℓf|` and the entrywise lengths of `df` are the Euclidean norms of the arrays of the
components `gradOf` and `rayOf`. Hence the face norms of the energy estimates are the `L²(dν_H)`
norms which appear in the completion of the face derivatives.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq)
open Optical.NormalizedPhase.Interval
open Wave (Point dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The square length of the projection orthogonal to a unit vector N. -/
theorem project_square {N : Fin 3 → ℝ} (hN : ∑ i, N i ^ 2 = 1) (d : Fin 3 → ℝ) :
    ∑ k, (d k - N k * ∑ i, N i * d i) ^ 2 = ∑ k, d k ^ 2 - (∑ i, N i * d i) ^ 2 := by
  simp only [Fin.sum_univ_three] at hN ⊢
  linear_combination (N 0 * d 0 + N 1 * d 1 + N 2 * d 2) ^ 2 * hN

variable {S : ℝ} {D : Data S} {W : Window S} {lam K : ℝ} {ι : Type*} [Fintype ι]

/-- The supremum over all faces of the norms `‖∇_Pf‖_{L²(dν_H)} + ‖ℓf‖_{L²(dν_H)}` of an array. -/
def Data.pairFaces (D : Data S) (W : Window S) (f : ι → ℝ × Space → ℂ) : ℝ≥0∞ :=
  ⨆ H : Face D W, eLpNorm (H.gradArray f) 2 H.measure + eLpNorm (H.rayValues f) 2 H.measure

namespace Face

variable (H : Face D W) {f g : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (Wave.Normal.strip W.a W.b))
  (hg : ContDiffOn ℝ ∞ g (Wave.Normal.strip W.a W.b)) (q : W.J × Space)

theorem gradOf_parts (k : Fin 3) : (H.gradOf f k q).re = (D.frameD k f (incl q)).re -
      H.normalComp k q * ∑ i, H.normalComp i q * (D.frameD i f (incl q)).re ∧
    (H.gradOf f k q).im = (D.frameD k f (incl q)).im -
      H.normalComp k q * ∑ i, H.normalComp i q * (D.frameD i f (incl q)).im := by
  simp only [gradOf,Complex.sub_re,Complex.sub_im,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.re_sum,Complex.im_sum,and_self]

include hf

theorem herm_screen : herm H.screen (f ∘ incl : W.J × Space → ℂ) q ^ 2 =
    ∑ k, ‖H.gradOf f k q‖ ^ 2 := by
  have h (k) := D.d_parts hf k
  have h₁ : (D.setting W).d (fun q : W.J × Space => (f (incl q)).re) q =
      fun k => (D.frameD k f (incl q)).re := funext fun k => congrFun (h k).1 q
  have h₂ : (D.setting W).d (fun q : W.J × Space => (f (incl q)).im) q =
      fun k => (D.frameD k f (incl q)).im := funext fun k => congrFun (h k).2 q
  rw [herm_sq]
  change H.screen (fun q : W.J × Space => (f (incl q)).re) q ^ 2 +
    H.screen (fun q : W.J × Space => (f (incl q)).im) q ^ 2 = _
  rw [H.screen_frame,H.screen_frame,h₁,h₂]
  have hN := H.normalComp_unit q
  refine (congrArg₂ (· + ·) (project_square hN _).symm (project_square hN _).symm).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply,(H.gradOf_parts q k).1,(H.gradOf_parts q k).2,pow_two,
    pow_two]

variable (hc : D.Cut W lam K)
include hc

theorem herm_rayLen : herm H.rayLen (f ∘ incl : W.J × Space → ℂ) q ^ 2 = ‖H.rayOf f q‖ ^ 2 := by
  have h (k) := D.d_parts hf k
  have h₁ (k) : (D.setting W).d (fun q : W.J × Space => (f (incl q)).re) q k =
      (D.frameD k f (incl q)).re := congrFun (h k).1 q
  have h₂ (k) : (D.setting W).d (fun q : W.J × Space => (f (incl q)).im) q k =
      (D.frameD k f (incl q)).im := congrFun (h k).2 q
  have h₃ := congrFun (hc.T_parts hf).1 q
  have h₄ := congrFun (hc.T_parts hf).2 q
  rw [herm_sq]
  change |H.ray (fun q : W.J × Space => (f (incl q)).re) q| ^ 2 +
    |H.ray (fun q : W.J × Space => (f (incl q)).im) q| ^ 2 = _
  rw [sq_abs,sq_abs,H.ray_frame,H.ray_frame,h₃,h₄,Complex.sq_norm,Complex.normSq_apply,pow_two,
    pow_two]
  have h₅ : H.rayOf f q = hc.normal.vel f (incl q) +
    ∑ i, H.normalComp i q • D.frameD i f (incl q) := rfl
  rw [h₅]
  simp only [h₁,h₂,Function.comp_apply,Complex.add_re,Complex.add_im,Complex.re_sum,Complex.im_sum,
    Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]

omit hc in
theorem herm_screenArray : herm H.screenArray (f ∘ incl : W.J × Space → ℂ) q =
    ‖H.gradArray (fun i => D.frameD i f) q‖ := by
  have h (i) := D.d_parts hf i
  have hs (i) := Framed.frameD_smooth (D := D.toFramed) hf i
  rw [EuclideanSpace.norm_eq,herm]
  refine congrArg Real.sqrt ?_
  change H.screenArray (fun q : W.J × Space => (f (incl q)).re) q ^ 2 +
    H.screenArray (fun q : W.J × Space => (f (incl q)).im) q ^ 2 = _
  rw [screenArray,screenArray,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),← Finset.sum_add_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).1,(h i).2]
  exact (herm_sq _ _ _).symm.trans (H.herm_screen (hs i) q)

theorem herm_rayArray : herm H.rayArray (f ∘ incl : W.J × Space → ℂ) q =
    ‖H.rayValues (fun i => D.frameD i f) q‖ := by
  have h (i) := D.d_parts hf i
  have hs (i) := Framed.frameD_smooth (D := D.toFramed) hf i
  rw [EuclideanSpace.norm_eq,herm]
  refine congrArg Real.sqrt ?_
  change H.rayArray (fun q : W.J × Space => (f (incl q)).re) q ^ 2 +
    H.rayArray (fun q : W.J × Space => (f (incl q)).im) q ^ 2 = _
  rw [rayArray,rayArray,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).1,(h i).2]
  refine Eq.trans ?_ (H.herm_rayLen (hs i) q hc)
  rw [herm_sq]
  exact congrArg₂ (· + ·) (sq_abs _).symm (sq_abs _).symm

omit hc in
theorem screen_norm : H.norm 2 (herm H.screen (f ∘ incl : W.J × Space → ℂ)) =
    eLpNorm (H.gradArray fun _ : Unit => f) 2 H.measure := by
  refine eLpNorm_congr_norm_ae (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (herm_nonneg _ _ _),EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (herm_nonneg H.screen _ q),H.herm_screen hf q,Fintype.sum_prod_type]
  simp only [Finset.univ_unique,Finset.sum_singleton]
  rfl

theorem rayLen_norm : H.norm 2 (herm H.rayLen (f ∘ incl : W.J × Space → ℂ)) =
    eLpNorm (H.rayValues fun _ : Unit => f) 2 H.measure := by
  refine eLpNorm_congr_norm_ae (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (herm_nonneg _ _ _),EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (herm_nonneg H.rayLen _ q),H.herm_rayLen hf q hc]
  simp only [Finset.univ_unique,Finset.sum_singleton]
  rfl

theorem derivNorm_eq : H.derivNorm (f ∘ incl : W.J × Space → ℂ) =
    eLpNorm (H.gradArray fun i => D.frameD i f) 2 H.measure +
      eLpNorm (H.rayValues fun i => D.frameD i f) 2 H.measure := by
  refine congrArg₂ (· + ·) (eLpNorm_congr_norm_ae (.of_forall fun q => ?_))
    (eLpNorm_congr_norm_ae (.of_forall fun q => ?_))
  · rw [Real.norm_of_nonneg (herm_nonneg _ _ _),H.herm_screenArray hf q]
  · rw [Real.norm_of_nonneg (herm_nonneg _ _ _),H.herm_rayArray hf q hc]

omit hc
include hg

theorem gradOf_sub (k : Fin 3) :
    H.gradOf (fun z => f z - g z) k q = H.gradOf f k q - H.gradOf g k q := by
  have h (i) : D.frameD i (fun z => f z - g z) (incl q) =
      D.frameD i f (incl q) - D.frameD i g (incl q) := Framed.frameD_sub hf hg i (incl_strip q)
  simp only [gradOf,h,smul_sub,Finset.sum_sub_distrib]
  abel

theorem rayOf_sub : H.rayOf (fun z => f z - g z) q = H.rayOf f q - H.rayOf g q := by
  have h (i) : D.frameD i (fun z => f z - g z) (incl q) =
      D.frameD i f (incl q) - D.frameD i g (incl q) := Framed.frameD_sub hf hg i (incl_strip q)
  have hd {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (Wave.Normal.strip W.a W.b)) :
      DifferentiableOn ℝ f (Wave.Normal.part W.a W.b univ) :=
    (hf.mono inter_subset_left).differentiableOn (by simp)
  have h' := timeD_sub W.lt isOpen_univ (hd hf) (hd hg) (p := incl q) ⟨incl_strip q,mem_univ _⟩
  simp only [rayOf,h,h',smul_sub,Finset.sum_sub_distrib]
  abel

omit hg

/-- The derivative arrays of a function which is smooth on the closed strip are continuous. -/
theorem pair_continuous : (∀ k, Continuous (H.gradOf f k)) ∧ Continuous (H.rayOf f) := by
  have h (k) : Continuous fun q : W.J × Space => D.frameD k f (incl q) :=
    strip_continuous (Framed.frameD_smooth hf k).continuousOn
  have hs : Continuous fun q => ∑ i, H.normalComp i q • D.frameD i f (incl q) :=
    continuous_finsetSum _ fun i _ => (H.normalComp_continuous i).smul (h i)
  have ht : Continuous fun q : W.J × Space => timeD W.a W.b f (incl q) :=
    strip_continuous (timeD_smooth hf).continuousOn
  have hn : Continuous fun q : W.J × Space => (D.lapseAt (incl q))⁻¹ := by
    refine ((D.n_continuous W).inv₀ fun q => (D.n_pos W q).ne').congr fun q => ?_
    exact congrArg Inv.inv (D.lapseAt_eq W q).symm
  exact ⟨fun k => (h k).sub ((H.normalComp_continuous k).smul hs),(hn.smul ht).add hs⟩

end Face

section Suprema

variable {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (Wave.Normal.strip W.a W.b))
  (hc : D.Cut W lam K)
include hf hc

theorem first_pair : D.firstFaces W (f ∘ incl : W.J × Space → ℂ) =
    D.pairFaces W fun _ : Unit => f :=
  iSup_congr fun H => congrArg₂ (· + ·) (H.screen_norm hf) (H.rayLen_norm hf hc)

theorem graph_pair : D.graphFaces W (f ∘ incl : W.J × Space → ℂ) =
    D.pairFaces W fun i => D.frameD i f :=
  iSup_congr fun H => H.derivNorm_eq hf hc

end Suprema
end Curvature.ProductSlab
