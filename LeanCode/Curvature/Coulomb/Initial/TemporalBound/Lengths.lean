import Curvature.Connection.Classes.TemporalBound
import Curvature.Connection.Equations.First
import Curvature.Connection.Temporal.Arrays
import Curvature.Connection.Temporal.PotentialLeaf

/-!
# Pointwise sizes in the equation of the temporal connection

For `st:fd038-2:initial-connection`. The identity for `T A_i` bounds the array `TA` by `|dA₀|`,
`|𝐑|` and the product `XZ` with `X = |A| + |a|` and `Z = |A| + |A₀|`. The three array lengths in the
bound for `Δ_g A₀` are at most X, `|dA| + |TA| + |dA₀|` and Z.
-/

open Filter Module Set Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.Initial.TemporalBound

open Connection
open Connection.Setting (lower_A lower_D)
open Connection.Temporal (array_entries)
open Connection.Temporal.ProductChart (upper_bound)
open Elliptic.ReferenceChart (Pair CurvatureEntries lowered lowered_sq curvature)

universe u v w

section Matrices

theorem abs_lower (U : Mat) (i j : Fin 4) : |lower U i j| = |U i j| :=
  sq_eq_sq_iff_abs_eq_abs _ _ |>.mp (lower_sq U i j)

theorem pairSq_sum (U : Mat) : pairSq U = ∑ ab : Pair, lower U ab.val.1 ab.val.2 ^ 2 :=
  Finset.sum_subtype _ (fun x => by simp) _

theorem comm_le {U W : Mat} {a b : ℝ} (hU : ∀ α β, |U α β| ≤ a) (hW : ∀ α β, |W α β| ≤ b)
    (α β : Fin 4) : |comm U W α β| ≤ 8 * (a * b) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hU 0 0)
  have hb : 0 ≤ b := (abs_nonneg _).trans (hW 0 0)
  have h {U W : Mat} {a b : ℝ} (ha : 0 ≤ a) (hU : ∀ α β, |U α β| ≤ a)
      (hW : ∀ α β, |W α β| ≤ b) : |(U * W) α β| ≤ 4 * (a * b) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun γ _ =>
      (abs_mul _ _).trans_le (mul_le_mul (hU α γ) (hW γ β) (abs_nonneg _) ha)).trans_eq ?_)
    simp
  change |(U * W) α β - (W * U) α β| ≤ _
  refine (abs_sub _ _).trans ((add_le_add (h ha hU hW) (h hb hW hU)).trans_eq ?_)
  ring

end Matrices

variable {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (p : M)

/-- The components `a_i` of the acceleration. -/
def accelEntries : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => C.a i p

/-- All lowered entries of the spacetime curvature. -/
def curvEntries : CurvatureEntries := curvature fun μ ν => C.F μ ν p

section Entries

theorem lower_matrix_D (μ ν α β : Fin 4) : lower (matrix (D I (C.e μ)) (C.A ν) p) α β =
    D I (C.e μ) (fun q => lower (C.A ν q) α β) p := by
  have h := congrArg (ev I p) (Derivation.map_smul (C.algebra.D μ) (sign α) (C.algebra.A ν α β))
  exact (h.trans (map_smul (ev I p) _ _)).symm

theorem lower_matrix_lap (ν α β : Fin 4) : lower (matrix C.lap (C.A ν) p) α β =
    C.lap (fun q => lower (C.A ν q) α β) p := by
  have h : C.algebra.lap (sign α • C.algebra.A ν α β) =
      sign α • C.algebra.lap (C.algebra.A ν α β) := by
    simp only [FrameAlgebra.lap,FrameAlgebra.div,Derivation.map_smul,smul_sub,Finset.smul_sum,
      mul_smul_comm]
  have h' := congrArg (ev I p) h
  rw [map_smul,C.ev_lap,C.ev_lap] at h'
  exact h'.symm

theorem spatial_le (i : Fin 3) (α β : Fin 4) : |C.A i.succ p α β| ≤ ‖C.spatialEntries p‖ := by
  rw [← abs_lower]
  exact upper_bound (f := lower (C.A i.succ p)) (lower_A i.succ) (norm_nonneg _)
    (fun ab => PiLp.norm_apply_le (C.spatialEntries p) (i,ab)) α β

theorem temporal_le (α β : Fin 4) : |C.A 0 p α β| ≤ ‖C.temporalEntries p‖ := by
  rw [← abs_lower]
  exact upper_bound (f := lower (C.A 0 p)) (lower_A 0) (norm_nonneg _)
    (fun ab => PiLp.norm_apply_le (C.temporalEntries p) ((),ab)) α β

theorem temporal_deriv_le (i : Fin 3) (α β : Fin 4) :
    |matrix (D I (C.e i.succ)) (C.A 0) p α β| ≤ ‖C.derivArray C.temporalEntries p‖ := by
  rw [← abs_lower]
  refine upper_bound (f := lower (matrix (D I (C.e i.succ)) (C.A 0) p)) (lower_D i.succ 0)
    (norm_nonneg _) (fun ab => ?_) α β
  rw [lower_matrix_D]
  exact PiLp.norm_apply_le (C.derivArray C.temporalEntries p) (i,((),ab))

theorem curvature_entry_le (μ ν α β : Fin 4) : |C.F μ ν p α β| ≤ ‖curvEntries C p‖ := by
  rw [← abs_lower]
  exact PiLp.norm_apply_le (curvEntries C p) (μ,ν,α,β)

theorem accel_le (i : Fin 3) : |C.a i p| ≤ ‖accelEntries C p‖ :=
  PiLp.norm_apply_le (accelEntries C p) i

/-- The coefficient `R_i^l = k_{il} + (A₀)^l_i`, with `k_{il} = (A_i)_{0l}`. -/
theorem coefficient_le (i l : Fin 3) :
    |C.R i l p| ≤ ‖C.spatialEntries p‖ + ‖C.temporalEntries p‖ := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (temporal_le C p l.succ i.succ))
  have h := spatial_le C p i 0 l.succ
  rwa [(C.boost_entries p i l).1,abs_neg] at h

end Entries

/-- The temporal identity for `A_i` in absolute values. -/
theorem rate_entry (i : Fin 3) (α β : Fin 4) : |matrix C.T (C.A i.succ) p α β| ≤
    ‖C.derivArray C.temporalEntries p‖ + ‖curvEntries C p‖ +
      12 * ((‖C.spatialEntries p‖ + ‖accelEntries C p‖) *
        (‖C.spatialEntries p‖ + ‖C.temporalEntries p‖)) := by
  have h := congrFun (congrFun (C.TA i p) α) β
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul] at h
  set a := ‖C.spatialEntries p‖
  set a₀ := ‖C.temporalEntries p‖
  set c := ‖accelEntries C p‖
  have ha : 0 ≤ a := norm_nonneg _
  have h₀ : 0 ≤ a₀ := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have h₁ := temporal_deriv_le C p i α β
  have h₂ := curvature_entry_le C p 0 i.succ α β
  have h₃ : |C.a i p * C.A 0 p α β| ≤ c * a₀ := by
    rw [abs_mul]
    exact mul_le_mul (accel_le C p i) (temporal_le C p α β) (abs_nonneg _) hc
  have h₄ : |∑ l, C.R i l p * C.A l.succ p α β| ≤ 3 * ((a + a₀) * a) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (coefficient_le C p i l) (spatial_le C p l α β)
        (abs_nonneg _) (by positivity))).trans_eq ?_)
    simp [a,a₀]
  have h₅ := comm_le (temporal_le C p) (spatial_le C p i) α β
  rw [h]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄))
      h₅).trans ?_)
  change _ + _ + c * a₀ + 3 * ((a + a₀) * a) + 8 * (a₀ * a) ≤ _
  nlinarith [mul_nonneg ha ha,mul_nonneg ha h₀,mul_nonneg hc ha,mul_nonneg hc h₀]

/-- `|TA| ≤ C (|dA₀| + |𝐑| + XZ)`. -/
theorem rate_le : ‖C.timeArray C.spatialEntries p‖ ≤
    18 * (‖C.derivArray C.temporalEntries p‖ + ‖curvEntries C p‖ +
      12 * ((‖C.spatialEntries p‖ + ‖accelEntries C p‖) *
        (‖C.spatialEntries p‖ + ‖C.temporalEntries p‖))) := by
  refine (array_entries (C.timeArray C.spatialEntries p)).2.trans ((Finset.sum_le_card_nsmul _ _
    (‖C.derivArray C.temporalEntries p‖ + ‖curvEntries C p‖ +
      12 * ((‖C.spatialEntries p‖ + ‖accelEntries C p‖) *
        (‖C.spatialEntries p‖ + ‖C.temporalEntries p‖))) fun k _ => ?_).trans_eq ?_)
  · have h := rate_entry C p k.1 k.2.val.1 k.2.val.2
    rw [← abs_lower] at h
    refine le_trans (le_of_eq (congrArg abs ?_)) h
    exact (lower_matrix_D C p 0 k.1.succ k.2.val.1 k.2.val.2).symm
  · rw [show (Finset.univ : Finset (Fin 3 × Pair)).card = 18 from by decide,nsmul_eq_mul]
    norm_num

section Lengths

theorem potLength_le : C.potLength p ≤ ‖C.spatialEntries p‖ + ‖accelEntries C p‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ : ∑ i : Fin 3, pairSq (C.A i.succ p) = ‖C.spatialEntries p‖ ^ 2 := by
    simp only [pairSq_sum]
    exact (lowered_sq fun i : Fin 3 => C.A i.succ p).symm
  have h₂ : ∑ i, C.a i p ^ 2 = ‖accelEntries C p‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq (accelEntries C p)).symm
  rw [h₁,h₂]
  nlinarith [mul_nonneg (norm_nonneg (C.spatialEntries p)) (norm_nonneg (accelEntries C p))]

theorem connLength_le : C.connLength p ≤ ‖C.spatialEntries p‖ + ‖C.temporalEntries p‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ : ∑ i : Fin 3, pairSq (C.A i.succ p) = ‖C.spatialEntries p‖ ^ 2 := by
    simp only [pairSq_sum]
    exact (lowered_sq fun i : Fin 3 => C.A i.succ p).symm
  have h₂ : pairSq (C.A 0 p) = ‖C.temporalEntries p‖ ^ 2 := by
    rw [pairSq_sum]
    exact ((lowered_sq fun _ : Unit => C.A 0 p).trans (Fintype.sum_unique _)).symm
  rw [h₁,h₂]
  nlinarith [mul_nonneg (norm_nonneg (C.spatialEntries p)) (norm_nonneg (C.temporalEntries p))]

theorem derLength_le : C.derLength p ≤ ‖C.derivArray C.spatialEntries p‖ +
    ‖C.timeArray C.spatialEntries p‖ + ‖C.derivArray C.temporalEntries p‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₁ : ∑ l : Fin 3, ∑ i : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A i.succ) p) =
      ‖C.derivArray C.spatialEntries p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [pairSq_sum,lower_matrix_D,Fintype.sum_prod_type]
    rfl
  have h₂ : ∑ i : Fin 3, pairSq (matrix C.T (C.A i.succ) p) =
      ‖C.timeArray C.spatialEntries p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairSq_sum]
    exact Finset.sum_congr rfl fun ab _ =>
      congrArg (· ^ 2) (lower_matrix_D C p 0 i.succ ab.val.1 ab.val.2)
  have h₃ : ∑ l : Fin 3, pairSq (matrix (D I (C.e l.succ)) (C.A 0) p) =
      ‖C.derivArray C.temporalEntries p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [pairSq_sum,lower_matrix_D,Fintype.sum_prod_type,Fintype.sum_unique]
    rfl
  rw [h₁,h₂,h₃]
  have x := norm_nonneg (C.derivArray C.spatialEntries p)
  have y := norm_nonneg (C.timeArray C.spatialEntries p)
  have z := norm_nonneg (C.derivArray C.temporalEntries p)
  nlinarith [mul_nonneg x y,mul_nonneg x z,mul_nonneg y z]

/-- Proposition `st:connection:A0`(c) for one independent entry, `|Δ_g A₀| ≤ 12960 (XY + X²Z)`. -/
theorem source_entry (hv : C.metric.Vacuum) (hc : C.Coulomb) (ab : Pair) :
    |C.lap (fun q => C.temporalEntries q ((),ab)) p| ≤ 12960 *
      ((‖C.spatialEntries p‖ + ‖accelEntries C p‖) * (‖C.derivArray C.spatialEntries p‖ +
          ‖C.timeArray C.spatialEntries p‖ + ‖C.derivArray C.temporalEntries p‖) +
        (‖C.spatialEntries p‖ + ‖accelEntries C p‖) * ((‖C.spatialEntries p‖ +
          ‖accelEntries C p‖) * (‖C.spatialEntries p‖ + ‖C.temporalEntries p‖))) := by
  obtain ⟨L,-,-,hL⟩ := temporal_connection.{u,v,w}
  have h := (hL C hv hc).2.2 p
  have h₁ : |C.lap (fun q => C.temporalEntries q ((),ab)) p| ≤
      √(pairSq (matrix C.lap (C.A 0) p)) := by
    refine Real.abs_le_sqrt ?_
    rw [pairSq_sum]
    refine le_trans (le_of_eq (congrArg (· ^ 2) ?_)) (Finset.single_le_sum
      (f := fun ab : Pair => lower (matrix C.lap (C.A 0) p) ab.val.1 ab.val.2 ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ab))
    exact (lower_matrix_lap C p 0 ab.val.1 ab.val.2).symm
  have hP : 0 ≤ C.potLength p := Real.sqrt_nonneg _
  have hD : 0 ≤ C.derLength p := Real.sqrt_nonneg _
  have hZ : 0 ≤ C.connLength p := Real.sqrt_nonneg _
  have kP := potLength_le C p
  have kD := derLength_le C p
  have kZ := connLength_le C p
  refine (h₁.trans h).trans ?_
  rw [mul_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact mul_le_mul kP (add_le_add kD (mul_le_mul kP kZ hZ (hP.trans kP)))
    (by positivity) (hP.trans kP)

end Lengths

end Curvature.Coulomb.Initial.TemporalBound
