import Curvature.LowReference.Prefix.RemainderPath
import Curvature.LowReference.Prefix.ScreensFaces

/-!
# Second derivatives of the potential on slices and signed faces

For `st:fd180-2:screens`. The norm Y of the wave estimate bounds the second frame derivatives of a
smooth scalar on every slice and the section derivatives of its frame derivatives on every level of
`u_σ`. Summation over the independent entries bounds `d²B` on the slices and `∇_P dB` on the faces.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Framed (len len_nonneg)
open Harmonic (X)

variable {s t : ℝ} {B : Framed s} {κ : Type*} [Fintype κ] {U : κ → ChartPoint → ℝ}

/-- The second frame derivatives of an array are bounded by the sum over its entries. -/
theorem Framed.second_entries (z : ChartPoint) :
    len (B.d (B.d U)) z ≤ ∑ a, len (B.d (B.ds (U a))) z := by
  let V (p : (Fin 3 × Fin 3) × κ) : ChartPoint → ℝ := B.d (B.d U) (p.1.1,p.1.2,p.2)
  have h : len (B.d (B.d U)) z = len V z :=
    (DivCurl.arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) κ)
      fun p => B.d (B.d U) p z).symm
  exact h.trans_le (len_partial_le V z)

/-- The slice norm of the second frame derivatives by the slice norms of the entries. -/
theorem Framed.second_leaf (hU : ∀ a, ContDiffOn ℝ ∞ (U a) (slab s)) (ht : t ∈ Icc 0 s) :
    B.leafSize t 2 (B.d (B.d U)) ≤ ∑ a, B.leafSize t 2 (B.d (B.ds (U a))) :=
  Recovery.extended_sum one_le_two (a := fun a x => len (B.d (B.ds (U a))) (t,x))
    (fun a => (Framed.len_continuous (fun p => B.d_smooth (B.ds_smooth (hU a)) p)
      ht).aestronglyMeasurable) (.of_forall fun x =>
        (Real.norm_of_nonneg (len_nonneg _ _)).trans_le (second_entries (t,x)))

end Curvature.Optical.Lapse

namespace Curvature.Strategy.Provisional.Geometry

open Angular (Space Sphere)
open Bel (ChartPoint)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S d : ℝ} (G : Geometry S d) {σ : Sign} {θ : Sphere} {v : ℝ} {u : ChartPoint → ℝ}

/-- The section derivatives of the frame derivatives of a scalar on a level, by the norm Y. -/
theorem screen_second (hu : ContDiffOn ℝ ∞ u (slab S)) {y : ℝ≥0∞}
    (hy : G.labelled.Y G.labelled.full (u ∘ incl) ≤ y)
    (h : ∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v) (i : Fin 3) :
    (G.levelFace σ θ v h).norm 2 ((G.levelFace σ θ v h).screen (G.ds u i ∘ incl)) ≤ y := by
  rw [← G.labelled_d hu i]
  refine (eLpNorm_mono_real fun q => ?_).trans ((le_self_add.trans
    (ProductSlab.Data.face_le_Y (u ∘ incl) (G.levelFace σ θ v h))).trans hy)
  rw [Real.norm_of_nonneg ((G.levelFace σ θ v h).screen_nonneg q _)]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j => (G.levelFace σ θ v h).screen
    (fun q => (G.labelled.setting G.labelled.full).d (u ∘ incl) q j) q ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The section derivatives `∇_P dU` of an array on a level, by the norms Y of its entries. -/
theorem screen_hessian {κ : Type*} [Fintype κ] {U : κ → ChartPoint → ℝ}
    (hU : ∀ a, ContDiffOn ℝ ∞ (U a) (slab S)) {y : κ → ℝ≥0∞}
    (hy : ∀ a, G.labelled.Y G.labelled.full (U a ∘ incl) ≤ y a) :
    eLpNorm (G.phases.screen σ θ (G.d U)) 2 (G.phases.face σ θ v) ≤ 3 * ∑ a, y a := by
  refine (G.screen_entries (G.d_smooth hU) (b := fun p => y p.2) fun h p =>
    G.screen_second (hU p.2) (hy p.2) h p.1).trans_eq ?_
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_const (∑ a, y a)).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end Curvature.Strategy.Provisional.Geometry

namespace Curvature.NormalRecord

open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The slice norms of the second frame derivatives of a scalar and of `dTu`, by the norm Y. -/
theorem Record.slices_second {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab N.S)) {y : ℝ≥0∞}
    (hy : N.datum.geometry.labelled.Y N.datum.geometry.labelled.full (f ∘ incl) ≤ y)
    {t : ℝ} (ht : t ∈ Icc 0 N.S) :
    N.datum.framed.leafSize t 2 (N.datum.framed.d (N.datum.framed.ds f)) +
      N.datum.framed.leafSize t 2 (N.datum.framed.ds (N.datum.framed.dT f)) ≤ y := by
  have h := ProductSlab.Data.slices_le_Y (D := N.datum.geometry.labelled)
    (W := N.datum.geometry.labelled.full) (f ∘ incl) ⟨t,ht⟩
  rw [← ProductSlab.herm_secondLen_real,← ProductSlab.herm_gradT_real] at h
  refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) (h.trans hy)
  · exact (N.normalData.product_secondNorm (W := N.normalData.product.full) hf ⟨t,ht⟩).symm
  · exact (N.normalData.product_gradTimeNorm (W := N.normalData.product.full) hf ⟨t,ht⟩).symm

/-- The slice norm of the second frame derivatives of the potential, by the norms Y. -/
theorem Record.potential_second {y : ℝ≥0∞} (hy : ∀ a, N.datum.geometry.labelled.Y
    N.datum.geometry.labelled.full (N.potentials a ∘ incl) ≤ y) {t : ℝ} (ht : t ∈ Icc 0 N.S) :
    N.datum.framed.leafSize t 2 (N.datum.framed.d (N.datum.framed.d N.potentials)) ≤ 18 * y := by
  refine (Framed.second_leaf N.potential_labels ht).trans ((Finset.sum_le_card_nsmul
    Finset.univ _ _ fun a _ => le_self_add.trans
      (N.slices_second (N.potential_labels a) (hy a) ht)).trans_eq ?_)
  have hc : Fintype.card (Fin 3 × Strategy.Pair) = 18 := by decide
  rw [Finset.card_univ,hc,nsmul_eq_mul]
  rfl

end Curvature.NormalRecord
