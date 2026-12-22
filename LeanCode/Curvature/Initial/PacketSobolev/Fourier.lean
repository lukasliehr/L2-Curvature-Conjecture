import Curvature.Initial.PacketInput.Estimates
import Curvature.Initial.Selected.Background
import Curvature.Sobolev.RealOperators

/-!
# Real Fourier norms for packet derivatives

Lemma `st:scalar-assembly:selected-packet:words`. The real Sobolev
class has exactly the Cartesian angular-frequency norm. One partial
derivative loses one order with constant one, independently of the
target dimension.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketSobolev
open Angular (Sphere Space)
open PacketInput (Parameters Input H2real)
open DiagonalCaps (Geometry H1real)
open Sobolev (L2Class Hs axis)

open Sobolev (MultiIndex directional coordinateDirections HasWeakDeriv HasWeakPartial)
open Selected.Background (real_unitary)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Space → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem supported (he : ∀ x, 3/2 ≤ ‖x‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Space) (3/2)) fun x hx => he x ?_
  exact (not_le.mp (mt mem_closedBall_zero_iff.mpr hx)).le

theorem unitary {s : ℝ} (hs : 0 ≤ s) (u : Hs.realSpace s 3 E) :
    Bounds.HxReal s (Hs.realPhysical hs u) = ‖u‖ₑ := by
  have he : Bounds.HxReal s (Hs.realPhysical hs u) ^ 2 = ‖u‖ₑ ^ 2 := by
    rw [Bounds.HxReal,Bounds.Hx_sq,real_unitary hs u]
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp he.le)
    ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp he.ge)

theorem realize (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (m : ℕ) :
    ∃ u : Hs.realSpace (m:ℝ) 3 E, ⇑(Hs.realPhysical (Nat.cast_nonneg m) u) =ᵐ[volume] f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : MemLp f 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  suffices hh : Sobolev.HasL2Partials m (hf.toLp f) by
    obtain ⟨u,hu⟩ := (Hs.mem_real_integer_iff m (hf.toLp f)).mpr hh
    exact ⟨u,by rw [hu]; exact hf.coeFn_toLp⟩
  intro α _
  have hv : ∀ l : List Space, MemLp (directional l f) 2 volume := by
    intro l
    have hu : ContDiff ℝ ∞ (directional l f) ∧ HasCompactSupport (directional l f) := by
      induction l with
      | nil => exact ⟨hs,hc⟩
      | cons i l ih =>
        exact ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,ih.2.fderiv_apply ℝ i⟩
    exact hu.1.continuous.memLp_of_hasCompactSupport hu.2
  have hg := hv (coordinateDirections α)
  exact ⟨hg.toLp _,HasWeakDeriv.congr (Selected.Background.classical hs α)
    (ae_restrict_of_ae hf.coeFn_toLp.symm) (ae_restrict_of_ae hg.coeFn_toLp.symm)⟩

theorem h1_eq (u : Hs.realSpace 1 3 E) (he : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f) :
    H1real f = ‖u‖ₑ := by
  have hf := (Lp.memLp _).ae_eq he
  rw [H1real,dif_pos hf,show hf.toLp f = Hs.realPhysical zero_le_one u from
    Lp.ext (hf.coeFn_toLp.trans he.symm),unitary]

theorem h2_eq (u : Hs.realSpace 2 3 E)
    (he : ⇑(Hs.realPhysical (by norm_num) u) =ᵐ[volume] f) :
    H2real f = ‖u‖ₑ := by
  have hf := (Lp.memLp _).ae_eq he
  rw [H2real,dif_pos hf,show hf.toLp f = Hs.realPhysical (by norm_num) u from
    Lp.ext (hf.coeFn_toLp.trans he.symm),unitary]

theorem physical_le {s : ℝ} {hs : 0 ≤ s} (u : Hs.realSpace s 3 E)
    (he : ⇑(Hs.realPhysical hs u) =ᵐ[volume] f) : eLpNorm f 2 volume ≤ ‖u‖ₑ := by
  rw [← eLpNorm_congr_ae he,← Lp.enorm_def,enorm_le_iff_norm_le,Hs.realPhysical_norm]
  exact Hs.physical_norm_le _ _

def part (f : Space → E) (j : Fin 3) (x : Space) := fderiv ℝ f x (axis j)

theorem partial_class {s t : ℝ} (ht : 0 ≤ t) (hst : s-1 = t) {h : 0 ≤ s}
    (hs : ContDiff ℝ ∞ f) (u : Hs.realSpace s 3 E)
    (he : ⇑(Hs.realPhysical h u) =ᵐ[volume] f) (j : Fin 3) :
    ∃ w : Hs.realSpace t 3 E,
      ⇑(Hs.realPhysical ht w) =ᵐ[volume] part f j ∧ ‖w‖ₑ ≤ ‖u‖ₑ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let α : MultiIndex 3 := Pi.single j 1
  have ht' : s - ((∑ i, α i : ℕ) : ℝ) = t := by simpa [α] using hst
  clear hst
  subst t
  refine ⟨Hs.derivativeOp s α u,?_,enorm_le_iff_norm_le.mpr (Hs.derivativeOp_bound α u)⟩
  have hd := Hs.derivativeOp_weak h α ht u
  have hh := HasWeakDeriv.unique hd (HasWeakDeriv.congr (Selected.Background.classical hs α)
    (ae_restrict_of_ae he.symm) .rfl)
  have heq : coordinateDirections α = [axis j] :=
    List.perm_singleton.mp (Sobolev.single_coordinate_perm j).symm
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ,heq] at hh
  exact hh

end Curvature.Initial.PacketSobolev
