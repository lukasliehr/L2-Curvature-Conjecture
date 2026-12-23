import Curvature.Connection.Equations.ElectricPotential
import Curvature.Recovery.Entry.Basic

/-!
# Two frame traces on the slab

For `st:fd171-2:principal`. The momentum identity writes `∑_i d_i k_ij` as a fixed combination of
products of two spatial connection entries, and the skew potential of the electric curvature writes
`∑_i d_i E_ij` as a fixed combination of products `A dA`. The coefficients are chosen before the
product and hold at every point of the closed slab.
-/

open Module Set
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection

universe u

open Family

theorem FrameAlgebra.div_k_mem {B : Type*} [CommRing B] [Algebra ℝ B] {E : FrameAlgebra B}
    (h : E.Vacuum) (j : Fin 3) : ∑ i, E.d i (E.k i j) ∈ E.cls ℝ (space * space) := by
  have hm : ∑ i, E.d i (E.k i j) = ∑ m, E.β m * E.k m j + ∑ i, ∑ m, E.r i m j * E.k i m := by
    have h := h.momentum j
    rw [FrameAlgebra.momentum] at h
    linear_combination h
  rw [hm]
  exact add_mem (sum_mem fun m _ => FrameAlgebra.mem_mul (E.β_mem ℝ m) (E.k_mem ℝ m j))
    (sum_mem fun i _ => sum_mem fun m _ => FrameAlgebra.mem_mul (E.r_mem ℝ i m j) (E.k_mem ℝ i m))

/-- The coefficients of the divergence of the second form, chosen before the frame. -/
theorem momentum_lists : ∃ c : Fin 3 → (space * space).Index → ℝ,
    ∀ (m : VacuumFrame.{u}) (j : Fin 3), ∑ i, m.frame.d i (m.frame.k i j) =
      ∑ h, c j h • m.frame.value (space * space) h := by
  choose c hc using fun j => FrameAlgebra.exists_values (fun m : VacuumFrame.{u} => m.frame)
    (FrameAlgebra.div_k_mem allVacuum_vacuum.{u} j)
  refine ⟨c,fun m j => Eq.trans ?_ (hc j m)⟩
  have h : m.proj.map (∑ i, allVacuum.d i (allVacuum.k i j)) =
      ∑ i, m.frame.d i (m.frame.k i j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (m.proj.d i _).trans (congrArg _ (m.proj.k i j))
  exact h.symm

end Curvature.Connection

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint)
open Connection (Family)
open Connection.Family
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {s : ℝ} {B : Framed s} {hm : B.Maximal} {z : ChartPoint}

theorem setting_k (q : B.times × Angular.Space) (i j : Fin 3) :
    (setting hm).k i j q = B.kk i j (incl q) := by
  rw [B.kk_eq (incl_slab q),← setting_A (hm := hm) i.succ q,
    ((setting hm).spatial_boost i j q).1,neg_neg]

theorem second_symm (hm : B.Maximal) (hz : z ∈ slab s) (i j : Fin 3) : B.kk i j z = B.kk j i z := by
  rw [← B.incl_over hz,← setting_k (hm := hm),← setting_k (hm := hm),Connection.Setting.k_symm]

/-- The two traces with coefficients that do not depend on the product. -/
theorem trace_lists : ∃ (c : Fin 3 → (space * space).Index → ℝ)
    (c' : Fin 3 → (space * space.d).Index → ℝ), ∀ {s : ℝ} (B : Framed s), B.Maximal → B.Vacuum →
      ∀ z ∈ slab s, ∀ j : Fin 3,
        ∑ i, B.ds (B.kk i j) i z = ∑ h, c j h * B.value (space * space) h z ∧
        ∑ i : Fin 3, B.ds (B.R (i.succ,0,j.succ,0)) i z =
          ∑ h, c' j h * B.value (space * space.d) h z := by
  obtain ⟨c,hc⟩ := Connection.momentum_lists.{0}
  obtain ⟨_,c',hc'⟩ := Connection.electric_skew_potential.{0,0,0}
  refine ⟨c,c',fun {s} B hm hv z hz j => ?_⟩
  have hv' := setting_vacuum (hm := hm) hv
  obtain ⟨q,rfl⟩ : ∃ q : B.times × Angular.Space, incl q = z := ⟨B.over z,B.incl_over hz⟩
  constructor
  · have h : ∑ i, (setting hm).algebra.d i ((setting hm).algebra.k i j) =
        ∑ h, c j h • (setting hm).algebra.value (space * space) h :=
      hc ((setting hm).vacuumFrame hv') j
    have h' := (congrArg (Connection.ev _ q) h).trans ((setting hm).ev_values (c j) q)
    rw [map_sum,Finset.sum_congr rfl fun h _ => congrArg (c j h * ·)
      (congrFun (setting_value hm (space * space) h) q)] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
    rw [(setting hm).ev_d,show ((setting hm).algebra.k i j).1 = B.kk i j ∘ incl from
      funext fun p => ((setting hm).ev_k p i j).trans (setting_k p i j)]
    exact (setting_ds q (B.kk_smooth i j) i).symm
  · have h := ((hc' (setting hm) hv').2.2.2.2.2) j q
    rw [Finset.sum_congr rfl fun h _ => congrArg (c' j h * ·)
      (congrFun (setting_value hm (space * space.d) h) q)] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [show (setting hm).electric i j = B.R (i.succ,0,j.succ,0) ∘ incl from
      funext fun p => setting_electric p i j]
    exact (setting_ds q (B.R_smooth _) i).symm

end Curvature.Optical.Lapse.Framed
