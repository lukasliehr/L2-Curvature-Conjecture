import Curvature.Optical.Massive.Lists.Pivot

/-!
# Reading a finite ambient pivot in coordinate volume

The same bounded change of density is used for the entire Hilbert
list. It intertwines the component projections with the fixed-leaf
maps of the individual tensor types.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace leaf_two orderOne orderOne_nonneg)
open Sharp.Frame.Pivot (transfer transfer_ae transfer_bound)
open Sobolev (L2Class)

variable {ι : Type*} [Fintype ι] {K : ℝ} (L : Leaf K)

abbrev Physical (p q : ι → ℕ) := L2Class 2 (Ambient p q)

def read (p q : ι → ℕ) : FullPivot L p q ≃L[ℝ] Physical p q := by
  let f : FullPivot L p q →L[ℝ] Physical p q :=
    transfer L.P.volume_ac (Real.sqrt_nonneg K) (fun u => (leaf_two L.P u).2)
  let g : Physical p q →L[ℝ] FullPivot L p q :=
    transfer (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg K)
      (fun u => (leaf_two L.P u).1)
  have he (u) : ⇑(f u) =ᵐ[volume] u := transfer_ae _ _ _ _
  have hd (v) : ⇑(g v) =ᵐ[L.P.μ] v := transfer_ae _ _ _ _
  exact {
    toLinearMap := f.toLinearMap
    invFun := g
    left_inv u := Lp.ext ((hd (f u)).trans (L.P.ae_iff.mpr (he u)))
    right_inv v := Lp.ext ((he (g v)).trans (L.P.ae_iff.mp (hd v)))
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

variable {p q : ι → ℕ}

theorem read_ae (u : FullPivot L p q) : ⇑(read L p q u) =ᵐ[volume] u :=
  transfer_ae L.P.volume_ac (Real.sqrt_nonneg K) (fun f => (leaf_two L.P f).2) u

theorem unread_ae (v : Physical p q) : ⇑((read L p q).symm v) =ᵐ[L.P.μ] v :=
  transfer_ae (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg K)
    (fun f => (leaf_two L.P f).1) v

theorem part_read (u : FullPivot L p q) (i : ι) :
    Sums.part i (read L p q u) = L.read (p i + q i) (Sums.part i u) := by
  apply Lp.ext
  filter_upwards [Sums.part_ae i (read L p q u),L.read_ae _ (Sums.part i u),read_ae L u,
    L.P.ae_iff.mp (Sums.part_ae i u)] with x he hh hx hi
  rw [he,hh,hx,hi]

theorem part_unread (u : Physical p q) (i : ι) :
    Sums.part i ((read L p q).symm u) = (L.read (p i + q i)).symm (Sums.part i u) := by
  apply (L.read (p i + q i)).injective
  rw [← part_read,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem read_bound (u : FullPivot L p q) : ‖read L p q u‖ ≤ √K * ‖u‖ :=
  transfer_bound L.P.volume_ac (Real.sqrt_nonneg K) (fun f => (leaf_two L.P f).2) u

theorem unread_bound (u : Physical p q) : ‖(read L p q).symm u‖ ≤ √K * ‖u‖ :=
  transfer_bound (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg K)
    (fun f => (leaf_two L.P f).1) u

def endpoint (K : ℝ) (p q : ι → ℕ) := max 1 (max (√K) (∑ i, orderOne K (p i + q i)))

theorem endpoint_ge : 1 ≤ endpoint K p q := le_max_left _ _
theorem endpoint_nonneg : 0 ≤ endpoint K p q := zero_le_one.trans endpoint_ge
theorem endpoint_sqrt : √K ≤ endpoint K p q := (le_max_left _ _).trans (le_max_right _ _)
theorem endpoint_order (i : ι) : orderOne K (p i + q i) ≤ endpoint K p q :=
  (Finset.single_le_sum (f := fun i => orderOne K (p i + q i))
    (fun _ _ => orderOne_nonneg _ _) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end Curvature.Optical.Massive
