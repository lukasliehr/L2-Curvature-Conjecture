import Curvature.Connection.Temporal.Improvement.Source

/-!
# The signed equations of the temporal connection on a product

For `st:a20-temporal-connection:improvement`. The lists of `st:x3-158:signed-sources` are evaluated
in product coordinates. The evaluations are smooth on the closed slab, they are the evaluations of
`st:connection:TA0` on its manifold, and the entries of `(Tq,b)` satisfy `Δ_g w = ∑ e_l G_l + G` on
every leaf including both caps.
-/

open Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family SourceIndex SourceList evalAt)
open Connection.Family (F₁ F₂)
open Harmonic (X laplacian)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I₃" => 𝓘(ℝ,X)

variable {s t : ℝ} {z : ChartPoint}

/-- An integral power of a positive smooth function is smooth. -/
theorem zpow_smoothOn {n : ChartPoint → ℝ} (hn : ContDiffOn ℝ ∞ n (slab s))
    (hn₀ : ∀ y ∈ slab s, 0 < n y) : ∀ r : ℤ, ContDiffOn ℝ ∞ (fun y => n y ^ r) (slab s)
  | .ofNat k => by
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact hn.pow k
  | .negSucc k => by
    simp only [zpow_negSucc]
    exact (hn.pow (k+1)).inv fun y hy => (pow_pos (hn₀ y hy) _).ne'

/-- A Laurent polynomial in a positive smooth function is smooth. -/
theorem evalAt_smoothOn (p : LaurentPolynomial ℝ) {n : ChartPoint → ℝ}
    (hn : ContDiffOn ℝ ∞ n (slab s)) (hn₀ : ∀ y ∈ slab s, 0 < n y) :
    ContDiffOn ℝ ∞ (fun y => evalAt p (n y)) (slab s) :=
  .sum fun r _ => contDiffOn_const.mul (zpow_smoothOn hn hn₀ r)

namespace Framed

variable (B : Framed s)

/-- The evaluation of a source list is smooth on the closed slab. -/
theorem evalList_smooth {S : Family} (L : SourceList S) :
    ContDiffOn ℝ ∞ (B.evalList L) (slab s) := by
  induction L with
  | nil => exact contDiffOn_const (c := (0:ℝ))
  | cons x L ih =>
    exact ((evalAt_smoothOn x.2 B.lapse_smooth fun y hy => B.n_pos hy).mul
      (B.value_smooth S x.1)).add ih

theorem source_smoothOn (i : SourceIndex) : ContDiffOn ℝ ∞ (B.source i) (slab s) :=
  B.evalList_smooth _

theorem flux_smoothOn (i : SourceIndex) (l : Fin 3) : ContDiffOn ℝ ∞ (B.flux i l) (slab s) :=
  B.evalList_smooth _

theorem entryW_smooth : ∀ i : SourceIndex, ContDiffOn ℝ ∞ (B.entryW i) (slab s)
  | .inl a => B.timeArray_smooth B.q_smooth (a.2,a.1)
  | .inr m => B.b_smooth m

variable {B} (hm : B.Maximal) (hv : B.Vacuum) (hc : B.Coulomb)
include hv hc

/-- The evaluations belong to the Laurent spans of the two families. -/
theorem source_spans (i : SourceIndex) :
    B.source i ∘ incl ∈ (setting hm).cls (setting hm).laurent F₁ ∧
      ∀ l, B.flux i l ∘ incl ∈ (setting hm).cls (setting hm).laurent F₂ := by
  obtain ⟨-,-,h₁,h₂,-⟩ := (setting hm).temporal_sources (setting_vacuum (hm := hm) hv)
    ((setting_coulomb (hm := hm)).mpr hc) i
  rw [setting_source] at h₁
  refine ⟨h₁,fun l => ?_⟩
  rw [← setting_flux]
  exact h₂ l

include hm in
/-- The signed equation `Δ_g w = ∑ e_l G_l + G` in the adapted frame. -/
theorem entry_laplacian (i : SourceIndex) (hz : z ∈ slab s) :
    B.lap (B.entryW i) z = ∑ l, B.ds (B.flux i l) l z + B.source i z := by
  have h := ((setting hm).temporal_sources (setting_vacuum (hm := hm) hv)
    ((setting_coulomb (hm := hm)).mpr hc) i).2.2.2.2 (B.over z)
  rw [setting_entry,setting_lap (B.entryW_smooth i),B.incl_over hz,setting_source] at h
  refine h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) ?_)
  · rw [setting_flux,setting_ds _ (B.flux_smoothOn i l),B.incl_over hz]
  · exact congrArg (B.source i) (B.incl_over hz)

include hm in
/-- The signed equation on a leaf, whose frame differentiates each full sum. -/
theorem entry_leaf_laplacian (i : SourceIndex) (ht : t ∈ Icc 0 s) (x : X) :
    laplacian (B.leaf_riemannian ht) (fun y => B.entryW i (t,y)) x = B.source i (t,x) +
      ∑ l, mvfderiv I₃ (fun y => B.flux i l (t,y)) x ((B.leafBasis ht).e x l) := by
  rw [B.laplacian_lap (B.entryW_smooth i) ht,entry_laplacian hm hv hc i ⟨ht,mem_univ x⟩,add_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ =>
    (congrFun (B.leafBasis_along ht (B.flux_smoothOn i l) l) x).symm)

end Framed

end Curvature.Optical.Lapse
