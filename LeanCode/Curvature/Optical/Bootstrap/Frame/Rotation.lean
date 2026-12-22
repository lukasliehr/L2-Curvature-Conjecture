import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.Optical.CutTrace.Real
import Curvature.Optical.CutTrace.Rotation
import Curvature.Optical.Massive.Leaf.Frame
import Curvature.Sharp.Sobolev.Real

/-!
# Rotation estimates on the prescribed cap

The half-order norm of the coordinate list is taken against dy.
Realization in the vector Sobolev space allows the use of the
two-dimensional endpoint embedding with the full square sum.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (Leaf frameLength)
open Sharp.PlaneSobolev (C C_pos half_range)
open Heat.Plane (Comparable)
open Sobolev (axis Hs)
open Sobolev.VectorDistribution (L1Loc real_agreement)

variable {K₀ η M : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem endpoints {f : X → E} {u : Hs.realSpace (1/2) 2 E}
    (hu : ⇑(Hs.realPhysical half_range.1.le u) =ᵐ[volume] f)
    (h : ‖u‖ₑ ≤ ENNReal.ofReal M) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal M ∧
    eLpNorm f 4 volume ≤ ENNReal.ofReal (C (1/2) * M) := by
  constructor
  · rw [← eLpNorm_congr_ae hu,← Lp.enorm_def]
    refine le_trans ?_ h
    rw [← ofReal_norm,Hs.realPhysical_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le _ _)
  · rw [← eLpNorm_congr_ae hu,ENNReal.ofReal_mul (C_pos half_range).le]
    exact (Sharp.PlaneSobolev.real_four u).trans (mul_le_mul_right h _)

namespace Root

variable (P : Comparable K₀)

theorem gamma_continuous (i : Fin 2) : Continuous (fun x => (plane P).Γ x i) :=
  ((leaf P).omega_smooth (axis i) 1 0).continuous

theorem rotation_bound (h : coordinate P ≤ ENNReal.ofReal M) :
    eLpNorm (plane P).Γ 2 volume ≤ ENNReal.ofReal M ∧
    eLpNorm (plane P).Γ 4 volume ≤ ENNReal.ofReal (C (1/2) * M) := by
  have hh : initial P ≤ ENNReal.ofReal M := le_add_self.trans h
  have h₀ (i : Fin 2) : CutTrace.size (1/2) (fun x => (plane P).Γ x i) < ⊤ :=
    (CutTrace.size_entry_le_listSize (1/2) (fun i x => (plane P).Γ x i) i).trans_lt
      (hh.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hl,u,he,hn⟩ := CutTrace.realizes_list (gamma_continuous P) h₀
  refine endpoints (u := u) ?_ (hn.trans_le hh)
  exact ((real_agreement half_range.1.le _ _).mp he.symm).symm.trans (L1Loc.repr_ofFunction ℝ hl)

theorem length_sq (x : X) :
    frameLength P (frame P) x ^ 2 = 2 * ∑ i, (plane P).rotation x (frame P x i)^2 := by
  let L := leaf P
  refine (L.square_length x).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := L.e x i
  have hd (j) : L.omega x v j j = 0 := by linarith only [L.omega_skew x v j j]
  change ∑ j, ∑ k, L.omega x v k j ^ 2 = 2 * L.omega x v 1 0 ^ 2
  simp only [Fin.sum_univ_two,hd,L.omega_skew x v 0 1]
  ring

theorem length_le (x : X) :
    frameLength P (frame P) x ≤ √(2*K₀) * ‖(plane P).Γ x‖ := by
  let v := ((leaf P).flat x).symm ((plane P).rotationForm x).toLinearMap
  have hv (w : X) : P.g x v w = (plane P).rotation x w :=
    DFunLike.congr_fun (((leaf P).flat x).apply_symm_apply _) w
  have he : P.g x v v = ∑ i, (plane P).rotation x (frame P x i)^2 := by
    refine (((leaf P).orthogonal x).squared v).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← ((leaf P).orthogonal x).coord]
    exact congrArg (· ^ (2:ℕ)) (hv (frame P x i))
  have hl := (inv_mul_le_iff₀ P.pos).mp (P.bounds x v).1
  have hu : P.g x v v ≤ ‖v‖ * ‖(plane P).Γ x‖ := by
    rw [hv,(plane P).rotation_inner]
    exact real_inner_le_norm _ _
  have hp := P.pos
  have hb : P.g x v v ≤ K₀ * ‖(plane P).Γ x‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hl,mul_le_mul_of_nonneg_left hu hp.le,
      sq_nonneg (‖v‖ - K₀*‖(plane P).Γ x‖)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [length_sq,← he,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [hb]

def twoCost (K₀ : ℝ) := √(2*K₀) * K₀
def fourCost (K₀ : ℝ) := √(2*K₀) * (C (1/2) * K₀)

theorem frame_bound (h : coordinate P ≤ ENNReal.ofReal (K₀*η)) :
    eLpNorm (frameLength P (frame P)) 2 volume ≤ ENNReal.ofReal (twoCost K₀ * η) ∧
    eLpNorm (frameLength P (frame P)) 4 volume ≤ ENNReal.ofReal (fourCost K₀ * η) := by
  have h' (x : X) : ‖frameLength P (frame P) x‖ ≤ √(2*K₀) * ‖(plane P).Γ x‖ :=
    (Real.norm_of_nonneg ((leaf P).length_nonneg x)).trans_le (length_le P x)
  obtain ⟨h₂,h₄⟩ := rotation_bound P h
  rw [twoCost,fourCost,mul_assoc,mul_assoc,mul_assoc (C (1/2)),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ⟨(eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h') 2).trans
    (mul_le_mul_right h₂ _),(eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h') 4).trans
    (mul_le_mul_right h₄ _)⟩

end Root
end Curvature.Optical.Bootstrap
