import Curvature.LowReference.CollarClasses
import Curvature.LowReference.ConnectionClasses
import Curvature.Terminal.WindowBounds.Frame

/-!
# The Sobolev paths of the curvature components

For `st:fm198-1:coordinate-curvature`. On a window `[a,b]` in the slab let `g,g⁻¹,n,n⁻¹` be smooth
paths into the bounded spaces and `D_xg,D_xn,k` smooth paths into the Sobolev spaces. Every entry of
the connection matrices in the basis `F = (T,∂₁,∂₂,∂₃)` is a sum of products of one Sobolev factor
with bounded factors. No time derivative of n and g occurs, since `∂_tg` enters through k only. One
time or space derivative keeps the class, hence all covariant curvature components are smooth paths
into every `H^m(dx)`.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal.WindowBounds

open Coulomb (Mat₃)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open LowReference
open Optical.Lapse (Framed)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient)
open Strategy.NormalGraph (curvatureArray metricArray secondArray)

variable {J : Time.Domain} (P : SlabMetric J) {a b : ℝ} {z : Event}

theorem window_slab (hI : Icc a b ⊆ J.carrier) : window a b ⊆ P.slab := prod_mono_left hI

/-- On a window inside the slab the derivatives `part` are those of the path classes. -/
theorem part_window (hab : a < b) (hI : Icc a b ⊆ J.carrier) {f : Event → ℝ}
    (hf : ContDiffOn ℝ ∞ f P.slab) (hz : z ∈ window a b) :
    part P 0 f z = timeDerivative a b f z ∧
      ∀ p : Fin 3, part P p.succ f z = spacePartial p f z := by
  have hs := (smooth_iff (V := ℝ) hab).mpr (hf.mono (window_slab P hI))
  have he : fderivWithin ℝ f P.slab z = fderivWithin ℝ f (window a b) z :=
    (fderivWithin_subset (window_slab P hI) (window_unique hab z hz)
      ((hf.differentiableOn (by simp)) z (window_slab P hI hz))).symm
  refine ⟨?_, fun p => ?_⟩
  · rw [part, he, timeDerivative_eq hab hs hz]
    rfl
  · rw [part, he, spacePartial_eq hs hz]
    rfl

/-- One derivative keeps the class. -/
theorem part_classH (hab : a < b) (hI : Icc a b ⊆ J.carrier) {f : Event → ℝ}
    (hf : ContDiffOn ℝ ∞ f P.slab) (h : ClassH a b f) (μ : Fin 4) : ClassH a b (part P μ f) := by
  induction μ using Fin.cases with
  | zero => exact (h.time hab).congr fun z hz => (part_window P hab hI hf hz).1
  | succ p => exact (h.space hab p).congr fun z hz => (part_window P hab hI hf hz).2 p

/-- The coefficient hypotheses on `[a,b]` for each entry. -/
structure Coefficients (a b : ℝ) : Prop where
  metric : ∀ i j, ClassB a b (gram P i j)
  inverse : ∀ i j, ClassC a b (dual P i j)
  lapse : ClassB a b P.n
  reciprocal : ClassC a b fun z => (P.n z)⁻¹
  second : ∀ i j, ClassH a b (shape P i j)

/-- The factor of `F_i` along the i-th coordinate direction. -/
def weight (i : Fin 4) (z : Event) : ℝ := split (P.n z)⁻¹ (fun _ => 1) i

theorem mixed_weight (i : Fin 4) (z : Event) : mixed P i z = weight P i z • direction i := by
  induction i using Fin.cases with
  | zero => simp [mixed, weight, direction, SlabMetric.T]
  | succ i => simp [mixed, weight, direction]

/-- The covariant components `𝐑(F_i,F_j,F_c,F_d) = 𝐠(R(F_i,F_j)F_d,F_c)`. -/
def component (i j c d : Fin 4) (z : Event) : ℝ :=
  P.metric z (P.curvature z (mixed P i z) (mixed P j z) (mixed P d z)) (mixed P c z)

theorem component_eq (hz : z ∈ P.slab) (i j c d : Fin 4) :
    component P i j c d z = weight P i z * weight P j z *
      split (-curvatureEntry P i j 0 d z)
        (fun m => ∑ l : Fin 3, curvatureEntry P i j l.succ d z * gram P l m z) c := by
  have h : P.metric z (∑ e, curvatureEntry P i j e d z • mixed P e z) (mixed P c z) =
      split (-curvatureEntry P i j 0 d z)
        (fun m => ∑ l : Fin 3, curvatureEntry P i j l.succ d z * gram P l m z) c := by
    induction c using Fin.cases with
    | zero => exact combination_normal P hz _
    | succ m => exact combination_axis P hz _ m
  rw [component, mixed_weight P i, mixed_weight P j]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [curvature_direction hz, h]
  ring

section Membership

variable {P} (hab : a < b) (hI : Icc a b ⊆ J.carrier) (h : Coefficients P a b)
include hab hI h

theorem gram_partial (p i j : Fin 3) : ClassH a b (part P p.succ (gram P i j)) :=
  ((h.metric i j).partialH p).congr fun _ hz =>
    (part_window P hab hI (gram_smooth P i j) hz).2 p

theorem normalPair_class (μ : Fin 4) (m : Fin 3) : ClassH a b (normalPair P μ m) := by
  induction μ using Fin.cases with
  | zero =>
    exact (h.lapse.partialH m).congr fun _ hz => (part_window P hab hI (n_smooth P) hz).2 m
  | succ i => exact (h.second i m).neg

theorem spacePair_class (μ : Fin 4) (j m : Fin 3) : ClassH a b (spacePair P μ j m) := by
  induction μ using Fin.cases with
  | zero => exact (ClassH.mul h.lapse.bounded (h.second j m)).neg
  | succ i => exact ClassH.mul (ClassC.const (1/2:ℝ)) (((gram_partial hab hI h i j m).add
      (gram_partial hab hI h j i m)).sub (gram_partial hab hI h m i j))

/-- The entries of the connection matrices `C_μ` are smooth paths into every `H^m(dx)`. -/
theorem coefficient_class (μ e d : Fin 4) : ClassH a b (coefficient P μ e d) := by
  induction e using Fin.cases with
  | zero =>
    induction d using Fin.cases with
    | zero => exact ClassH.zero
    | succ j => exact normalPair_class hab hI h μ j
  | succ l =>
    induction d using Fin.cases with
    | zero =>
      exact (ClassH.sum Finset.univ fun m _ => ClassH.mul (h.inverse m l)
        (normalPair_class hab hI h μ m)).congr fun z _ =>
          show (∑ m, normalPair P μ m z * dual P m l z) = ∑ m, dual P m l z * normalPair P μ m z
          from Finset.sum_congr rfl fun _ _ => mul_comm _ _
    | succ j =>
      exact (ClassH.sum Finset.univ fun m _ => ClassH.mul (h.inverse m l)
        (spacePair_class hab hI h μ j m)).congr fun z _ =>
          show (∑ m, spacePair P μ j m z * dual P m l z) = ∑ m, dual P m l z * spacePair P μ j m z
          from Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem curvatureEntry_class (μ ν e d : Fin 4) : ClassH a b (curvatureEntry P μ ν e d) :=
  ((part_classH P hab hI (coefficient_smooth P ν e d) (coefficient_class hab hI h ν e d) μ).sub
    (part_classH P hab hI (coefficient_smooth P μ e d) (coefficient_class hab hI h μ e d) ν)).add
      (ClassH.sum Finset.univ fun f _ =>
        (ClassH.mul (coefficient_class hab hI h μ e f).toC (coefficient_class hab hI h ν f d)).sub
          (ClassH.mul (coefficient_class hab hI h ν e f).toC (coefficient_class hab hI h μ f d)))

omit hab hI in
theorem weight_class (i : Fin 4) : ClassC a b (weight P i) := by
  induction i using Fin.cases with
  | zero => exact h.reciprocal
  | succ i => exact ClassC.const 1

/-- The covariant curvature components in `F = (T,∂₁,∂₂,∂₃)` are smooth paths into every
`H^m(dx)`. -/
theorem component_class (i j c d : Fin 4) : ClassH a b (component P i j c d) := by
  have hc : ClassH a b fun z => split (-curvatureEntry P i j 0 d z)
      (fun m => ∑ l : Fin 3, curvatureEntry P i j l.succ d z * gram P l m z) c := by
    induction c using Fin.cases with
    | zero => exact (curvatureEntry_class hab hI h i j 0 d).neg
    | succ m =>
      exact (ClassH.sum Finset.univ fun l _ => ClassH.mul (h.metric l m).bounded
        (curvatureEntry_class hab hI h i j l.succ d)).congr fun z _ =>
          show (∑ l : Fin 3, curvatureEntry P i j l.succ d z * gram P l m z) =
            ∑ l : Fin 3, gram P l m z * curvatureEntry P i j l.succ d z
          from Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact (ClassH.mul ((weight_class h i).mul (weight_class h j)) hc).congr fun _ hz =>
    component_eq P (window_slab P hI hz) i j c d

end Membership

/-! ### The hypotheses for the arrays -/

/-- The coefficient paths of the lemma for the arrays `(g_ij)`, n and `(k_ij)` on `[a,b]`, with all
orders in time and space. -/
structure CoefficientPaths (a b : ℝ) (g : ℝ → X → Mat₃) (n : ℝ → X → ℝ) (k : ℝ → X → Mat₃) :
    Prop where
  bounded_metric : ∀ m, BoundedPath a b ⊤ m g
  bounded_inverse : ∀ m, BoundedPath a b ⊤ m fun t x => (g t x)⁻¹
  bounded_lapse : ∀ m, BoundedPath a b ⊤ m n
  bounded_reciprocal : ∀ m, BoundedPath a b ⊤ m fun t x => (n t x)⁻¹
  metric_path : ∀ m, SobolevPath a b ⊤ m fun t => classicalGradient (g t)
  lapse_path : ∀ m, SobolevPath a b ⊤ m fun t => classicalGradient (n t)
  second_path : ∀ m, SobolevPath a b ⊤ m k

/-- The entries `k_ij` of the second form. -/
theorem second_shape (hz : z ∈ P.slab) (i j : Fin 3) :
    Coulomb.Leaf.secondArray P z.1 z.2 i j = shape P i j z :=
  (Coulomb.Leaf.secondArray_apply P ⟨z.1,hz.1⟩ z.2 i j).trans
    ((Coulomb.Leaf.second_eq P ⟨z.1,hz.1⟩ z.2 (axis i) (axis j)).trans (shape_eq P hz i j).symm)

/-- The paths of the arrays give the paths of the entries. -/
theorem CoefficientPaths.coefficients (hab : a < b) (hI : Icc a b ⊆ J.carrier)
    (h : CoefficientPaths a b (Coulomb.Leaf.array P) (fun t x => P.n (t,x))
      (Coulomb.Leaf.secondArray P)) : Coefficients P a b := by
  have hg : ClassC a b fun z => Coulomb.Leaf.array P z.1 z.2 :=
    ClassC.of_paths hab h.bounded_metric
  have hn : ClassC a b P.n := ClassC.of_paths hab h.bounded_lapse
  have he (i j : Fin 3) (z : Event) : gram P i j z = Coulomb.Leaf.array P z.1 z.2 i j :=
    congrFun (congrFun (gram_array P z) i) j
  refine ⟨fun i j => ?_, fun i j => ?_, ⟨hn, smooth_gradient hab hn.smooth, h.lapse_path⟩,
    ClassC.of_paths hab h.bounded_reciprocal, fun i j => ⟨?_, fun m => ?_⟩⟩
  · exact ((⟨hg, smooth_gradient hab hg.smooth, h.metric_path⟩ :
      ClassB a b fun z => Coulomb.Leaf.array P z.1 z.2).linear (JetData.matrixEntry i j)).congr
        fun z _ => he i j z
  · refine ((ClassC.of_paths (f := fun z => (Coulomb.Leaf.array P z.1 z.2)⁻¹) hab
      h.bounded_inverse).linear (JetData.matrixEntry i j)).congr fun z _ => ?_
    rw [dual, gram_array]
    rfl
  · exact (smooth_iff hab).mpr ((shape_smooth P i j).mono (window_slab P hI))
  · exact ((h.second_path m).linear (JetData.matrixEntry i j)).congr fun t ht => funext fun x =>
      (second_shape P (z := (t,x)) ⟨hI ht, mem_univ _⟩ i j).symm

/-! ### Framed products -/

section Framed

variable {S : ℝ} (B : Framed S)

/-- The covariant components are the entries of the curvature array of the framed product. -/
theorem component_framed (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) (z : Event) :
    component B.slabMetric i.1 i.2.1 i.2.2.1 i.2.2.2 z = curvatureArray B z.1 z.2 i := rfl

variable {B} (hab : a < b) (hs : Icc a b ⊆ Icc 0 S)
  (h : CoefficientPaths a b (metricArray B) (fun t x => B.n (t,x)) (secondArray B))
include hab hs h

theorem framed_coefficients : Coefficients B.slabMetric a b :=
  CoefficientPaths.coefficients B.slabMetric hab hs
    { bounded_metric := fun m => (h.bounded_metric m).congr fun t _ => funext fun x =>
        restrict_array B.length Subset.rfl t x
      bounded_inverse := fun m => (h.bounded_inverse m).congr fun t _ => funext fun x =>
        congrArg (·⁻¹) (restrict_array B.length Subset.rfl t x)
      bounded_lapse := h.bounded_lapse
      bounded_reciprocal := h.bounded_reciprocal
      metric_path := fun m => (h.metric_path m).congr fun t _ => congrArg classicalGradient
        (funext fun x => restrict_array B.length Subset.rfl t x)
      lapse_path := h.lapse_path
      second_path := fun m => (h.second_path m).congr fun _ ht => funext fun x =>
        restrict_second B.length Subset.rfl (hs ht) x }

/-- The curvature array of a framed product is a smooth path into every `H^m(dx)`. -/
theorem curvature_class : ClassH a b fun z => curvatureArray B z.1 z.2 :=
  (ClassH.array_iff (U := fun i z => curvatureArray B z.1 z.2 i)).mpr fun i =>
    component_class hab hs (framed_coefficients hab hs h) i.1 i.2.1 i.2.2.1 i.2.2.2

end Framed

end Curvature.Terminal.WindowBounds
