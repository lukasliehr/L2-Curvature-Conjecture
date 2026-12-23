import Curvature.LowReference.Improvement.DualNorms
import Curvature.LowReference.Prefix.Prefix
import Curvature.ProductSlab.FixedConnection.Result
import Curvature.ProductSlab.Impulse.ShortData
import Curvature.ProductSlab.WaveTransfer.Entries
import Curvature.Strategy.PrefixWaves.Data
import Curvature.Strategy.PrefixWaves.Lengths
import Curvature.Strichartz.FixedFace.CutLabels

/-!
# The arrays of a geometry on the product of the short data

For Lemma `st:fd180-2:uniform`. The product of the short data over the wave product of a geometry
has the frame, the metrics and the leaf measures of the framed product in the original labels. So
the lengths of an array, of its frame derivatives and of its ordered second derivatives agree, and
also the curl, the arrays in (B9) and (B10) and the compact test suprema on the leaves.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Improvement

open Angular (Space)
open Bel (ChartPoint)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalizedPhase.Interval
open ProductSlab.FixedPhase (Entries Product)
open ProductSlab.Impulse (ShortChart)
open Strategy (Pair)
open Strategy.Provisional (Geometry)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S d : ℝ} (G : Geometry S d) {Λ K ε M η r : ℝ}
    (H : ShortChart G.labelled Λ K ε M η r) {z : ChartPoint} {t : ℝ}

/-- A point of the closed slab as a point of the wave product. -/
def slabPoint (hz : z ∈ slab S) : G.labelled.full.J × Space := (⟨z.1,hz.1⟩,z.2)

section Geometry

/-- The spatial frame of the product. -/
theorem product_frame (hz : z ∈ slab S) (i : Fin 3) :
    H.slab.product.e i z = (G.e i.succ z).2 := by
  let D := G.labelled
  let q := slabPoint G hz
  have h₁ : dι q ((D.setting D.full).e i.succ q) = (0,D.leg D.full i q) := by
    rw [D.frame_coordinate D.full i q]
    exact ProductSlab.dι_coordinate _ q
  have h₂ : dι q ((D.setting D.full).e i.succ q) = G.e i.succ (incl q) :=
    (congrArg (dι q) (Strichartz.FixedFace.full_frame D.toFramed q i.succ)).trans
      (G.toFramed.dι_frame q i.succ)
  have h₃ := congrArg Prod.snd (h₁.symm.trans h₂)
  exact ((H.slab_eq q).2.2.1 i).trans h₃

/-- The leaf metrics of the product. -/
theorem product_leaf (ht : t ∈ Icc 0 S) (x : Space) : H.slab.product.leaf (t,x) = G.g (t,x) :=
  (H.slab_leaf (t,x)).trans (congrFun (Strategy.PrefixWaves.labelled_leaf G ht) x)

/-- The leaf measures of the product. -/
theorem product_measure (ht : t ∈ Icc 0 S) : H.slab.product.μ t = G.leaf t :=
  (H.slab_slice ⟨t,ht⟩).trans (Strategy.PrefixWaves.labelled_measure G G.labelled.full ⟨t,ht⟩)

/-- The frame derivatives of a function on the slices. -/
theorem product_d {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S)) (hz : z ∈ slab S)
    (i : Fin 3) : H.slab.product.d i f z = G.ds f i z :=
  (congrArg (fderiv ℝ (fun y => f (z.1,y)) z.2) (product_frame G H hz i)).trans
    (G.toFramed.fderiv_slice hf hz.1 z.2 i)

end Geometry

section Lengths

variable {ι : Type*} [Fintype ι] {F : ChartPoint → EuclideanSpace ℝ ι} {U : ι → ChartPoint → ℝ}
    (h : ∀ z ∈ slab S, ∀ a, F z a = U a z)

include h in
theorem value_len (hz : z ∈ slab S) : ‖F z‖ = len U z := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  rw [Real.norm_eq_abs,sq_abs,h z hz]

variable (hF : ContDiffOn ℝ ∞ F (slab S))
include h hF

/-- The components of the frame derivatives of an array. -/
theorem component_d (hz : z ∈ slab S) (i : Fin 3) (a : ι) :
    H.slab.product.d i F z a = G.d U (i,a) z := by
  have hs : ContDiffOn ℝ ∞ (fun q => F q a) (slab S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn hF
  refine (H.slab.product.d_clm hF hz i (EuclideanSpace.proj (𝕜 := ℝ) a)).symm.trans
    ((product_d G H hs hz i).trans ?_)
  exact G.ds_congr hz (fun y hy => h y hy a) i

theorem grad_len (hz : z ∈ slab S) : ‖H.slab.product.grad F z‖ = len (G.d U) z := by
  rw [PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (Fintype.sum_prod_type fun a : Fin 3 × ι => G.d U a z ^ 2).symm)
  rw [Product.grad_apply,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs,component_d G H h hF hz]

theorem grad₂_len (hz : z ∈ slab S) : ‖H.slab.product.grad₂ F z‖ = len (G.d (G.d U)) z := by
  have h₁ (j : Fin 3) (y : ChartPoint) (hy : y ∈ slab S) (a : ι) :
      H.slab.product.d j F y a = G.d U (j,a) y := component_d G H h hF hy j a
  rw [PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Product.grad₂_apply,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs,component_d G H (h₁ j) (H.slab.product.d_smooth hF j) hz]
  rfl

end Lengths

section Norms

variable {W : Type*} [NormedAddCommGroup W] {ι : Type*} [Fintype ι] {f : ChartPoint → W}
    {U : ι → ChartPoint → ℝ} (h : ∀ z ∈ slab S, ‖f z‖ = len U z)
include h

theorem product_sliceNorm (ht : t ∈ Icc 0 S) (p : ℝ≥0∞) :
    H.slab.product.sliceNorm p f t = G.leafSize t p U := by
  rw [Product.sliceNorm,product_measure G H ht]
  exact eLpNorm_congr_norm_ae (.of_forall fun x =>
    (h (t,x) ⟨ht,mem_univ x⟩).trans (Real.norm_of_nonneg (len_nonneg _ _)).symm)

/-- The mixed norms on the product. -/
theorem product_mixed (q p : ℝ≥0∞) : H.slab.product.mixed q p f = G.mixed q p U := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact product_sliceNorm G H h ht p

end Norms

section Arrays

/-- The entries of the spatial connection. -/
theorem entries_apply (hz : z ∈ slab S) (a : Fin 3 × Pair) :
    G.labelled.entriesAt z a = G.pairs a z :=
  (G.labelled.entriesAt_incl (slabPoint G hz) a.1 a.2).trans
    (Strategy.PrefixWaves.labelled_conn G G.labelled.full (slabPoint G hz) _ _ _)

/-- A spatial array with values in the space of the entries. -/
def arrayVector (U : Fin 3 × Pair → ChartPoint → ℝ) (z : ChartPoint) : Entries :=
  WithLp.toLp 2 fun a => U a z

variable {U : Fin 3 × Pair → ChartPoint → ℝ} (hU : ∀ a, ContDiffOn ℝ ∞ (U a) (slab S))
include hU

theorem arrayVector_smooth : ContDiffOn ℝ ∞ (arrayVector U) (slab S) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 × Pair => ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr hU)

/-- The curl of the array on the product. -/
theorem product_curl (hz : z ∈ slab S) (a : Fin 3 × Pair) :
    H.slab.product.curl (arrayVector U) z a = curlArray (G.d U) a z := by
  change ∑ j, ∑ k, WeylArray.epsilon a.1 j k * H.slab.product.d j (U (k,a.2)) z =
    ∑ j, ∑ k, WeylArray.epsilon a.1 j k * G.ds (U (k,a.2)) j z
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    congrArg (WeylArray.epsilon a.1 j k * ·) (product_d G H (hU (k,a.2)) hz j)

omit hU

/-- The frame derivatives of the entries of the connection. -/
theorem entry_d (hz : z ∈ slab S) (a : Fin 3 × Pair) (i : Fin 3) :
    H.slab.product.d i (fun p => G.labelled.entriesAt p a) z = G.ds (G.pairs a) i z :=
  (H.slab.product.d_congr (fun _ hy => entries_apply G hy a) hz i).trans
    (product_d G H (G.pairs_smooth a) hz i)

/-- The array (B9) on the product. -/
theorem product_null (hz : z ∈ slab S) (a : (Fin 3 × Fin 3) × (Fin 3 × Pair) × (Fin 3 × Pair)) :
    H.slab.product.nullArray G.labelled.entriesAt a z =
      Recovery.ForcingClasses.nullArray G.toFramed a z :=
  congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (entry_d G H hz a.2.1 a.1.1) (entry_d G H hz a.2.2 a.1.2))
    (congrArg₂ (· * ·) (entry_d G H hz a.2.1 a.1.2) (entry_d G H hz a.2.2 a.1.1))

/-- The array (B10) on the product. -/
theorem product_cross (hz : z ∈ slab S) (a : (Fin 3 × Fin 3) × Pair × Pair) :
    H.slab.product.crossArray G.labelled.entriesAt a z =
      Recovery.ForcingClasses.crossArray G.toFramed a z :=
  Finset.sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) (entry_d G H hz (l,a.2.1) a.1.1) (entry_d G H hz (a.1.2,a.2.2) l)

/-- The compact test suprema on the leaves. -/
theorem product_dual {κ : Type*} [Fintype κ] {Z Y : κ → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ slab S, Z a z = Y a z) (ht : t ∈ Icc 0 S) :
    H.slab.product.arrayDual Z t = G.arrayDual t Y := by
  refine Eq.trans ?_ (H.slab.product.arrayDual_fields G.toFramed.metricFamily ht
    (fun x => (product_leaf G H ht x).symm) Y).symm
  exact congrArg (Recovery.ArrayDual.dualNorm fun x => H.slab.product.leaf (t,x))
    (funext fun x => congrArg (WithLp.toLp 2) (funext fun a => h a (t,x) ⟨ht,mem_univ x⟩))

end Arrays

end Curvature.LowReference.Improvement
