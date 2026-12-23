import Curvature.LowReference.Forcing.Quantities
import Curvature.LowReference.Prefix.EllipticData
import Curvature.Optical.Lapse.Potential.Low

/-!
# The potential of the record as an input of the massless forcing theorem

For `st:fd180-2:forcing`. Each independent entry of the potential has its low norms among distinct
summands of the low potential theorem, so the low bound for one entry has the same constant. The
quantities (B5), (B6), (B7) and (B9), (B10) at the final time are the norms of the arrays of the
product in `L²(dV)` and bounds of the dual norms. Together with the equation `-ΔB = curl A` and the
path of `□B` in the energy space these are the hypotheses of `st:a20-massless:forcing`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Strategy (Pair)

private theorem drop_three (a b c d e f g h i j : ℝ≥0∞) :
    d + (c + b) + (j + f + g + h) ≤ a + b + c + (d + e + f + g + h) + (i + j) :=
  (le_self_add (b := a + e + i)).trans_eq (by ring)

/-- The low norms of one independent entry are distinct summands of the bound for the potential. -/
theorem LowPotential.entry_low {P : PotentialParameters} {S m : ℝ} {D : PotentialData P S m} {C : ℝ}
    (H : LowPotential D C) (a : Fin 3 × Pair) : let u := D.potentials a
    D.mixed ⊤ 2 (D.ds u) + (D.mixed ⊤ 6 (D.ds u) + D.mixed ⊤ 6 (fun _ : Unit => D.dT u)) +
      (D.mixed ⊤ 2 (fun _ : Unit => D.spatialWave u) + D.mixed ⊤ 2 (D.hessArray u) +
        D.mixed ⊤ 2 (D.ds (D.dT u)) + D.mixed ⊤ 2 (D.dt (D.ds u))) ≤ ENNReal.ofReal (C*m) := by
  intro u
  have h {ι κ : Type} [Fintype ι] [Fintype κ] {φ : κ → ι} (hφ : Function.Injective φ) (q : ℝ≥0∞)
      (V : ι → ChartPoint → ℝ) : D.mixed ⊤ q (fun k => V (φ k)) ≤ D.mixed ⊤ q V :=
    Fields.mixed_mono fun z _ => arrayNorm_injective hφ fun a => V a z
  have hu : Function.Injective fun _ : Unit => a := fun _ _ _ => rfl
  have hi : Function.Injective fun i : Fin 3 => (i,a) := fun _ _ h => (Prod.mk.inj h).1
  have hj : Function.Injective fun i : Fin 3 × Fin 3 => (i,a) := fun _ _ h => (Prod.mk.inj h).1
  refine le_trans ?_ H.mixed
  rw [PotentialData.potentialSum]
  refine le_trans ?_ (drop_three _ _ _ _ _ _ _ _ _ _)
  exact add_le_add (add_le_add (h hi 2 (D.d D.potentials)) (add_le_add
    (h hi 6 (D.d D.potentials)) (h hu 6 (D.dt D.potentials)))) (add_le_add (add_le_add (add_le_add
      (h hu 2 fun a => D.spatialWave (D.potentials a)) (h hj 2 (D.hessians D.potentials)))
        (h hi 2 (D.d (D.dt D.potentials)))) (h hi 2 (D.dt (D.d D.potentials))))

end Curvature.Optical.Lapse

namespace Curvature.NormalRecord.Record

open Initial.Annulus (Parameters)
open Optical.Lapse
open Strategy (Label Pair)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The quantities (B5), (B6), (B7), (B9) and (B10) at the final time are at most `b`. -/
def QuadraticBounds (b : ℝ) : Prop :=
  ∀ j ∈ ({.b5,.b6,.b7,.b9,.b10} : Finset Label),
    N.datum.R.Φ N.length.1 le_rfl (some j) ≤ ENNReal.ofReal b

variable {N} {P : PotentialParameters}

/-- The potential of the record with the five bounds satisfies the hypotheses of the massless
forcing theorem at the low constant. -/
theorem EllipticBounds.triple (H : N.EllipticBounds P) {C b : ℝ}
    (hP : LowPotential H.potentialData C) (hb : N.q.m^2 ≤ b) (hΦ : N.QuadraticBounds b) :
    MasslessTriple H.forcingData (max 1 C) b N.potentialMatrix where
  size_le := hb
  smooth := N.potentialMatrix_smooth
  skew l z _ α β := N.potentialMatrix_skew l z α β
  poisson l z hz α β := by
    refine Eq.trans ?_ (hP.poisson z.1 hz.1 z.2 l α β)
    exact congrArg Neg.neg (N.datum.framed.lap_leaf (N.potentialMatrix_smooth l α β) hz.1 z.2).symm
  energy l κ := by
    obtain ⟨u,-,hu⟩ := hP.wave l κ.val.1 κ.val.2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨u t,(hu t ht).1⟩
  low l κ := (hP.entry_low (l,κ)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) N.q.m_pos.le))
  transport := ((N.datum.R.S.framed_transport N.datum.R.label).trans
    (N.datum.R.S.Φ_b5 _ N.length.1 le_rfl).symm).trans_le (hΦ .b5 (by decide))
  potential := ((N.datum.R.S.framed_potential N.datum.R.label N.potential.smooth
    fun a z _ => N.potentialMatrix_pair a.1 a.2 z).trans
      (N.potential.Φ_b6 _ N.length.1 le_rfl).symm).trans_le (hΦ .b6 (by decide))
  electric := ((N.datum.R.S.framed_electric N.datum.R.label N.potential.smooth
    fun a z _ => N.potentialMatrix_pair a.1 a.2 z).trans
      (N.potential.Φ_b7 _ N.length.1 le_rfl).symm).trans_le (hΦ .b7 (by decide))
  null := (N.datum.R.S.framed_null N.datum.R.label).trans
    ((N.datum.R.S.Φ_b9 _ N.length.1 le_rfl).symm.trans_le (hΦ .b9 (by decide)))
  cross := (N.datum.R.S.framed_cross N.datum.R.label).trans
    ((N.datum.R.S.Φ_b10 _ N.length.1 le_rfl).symm.trans_le (hΦ .b10 (by decide)))

end Curvature.NormalRecord.Record
