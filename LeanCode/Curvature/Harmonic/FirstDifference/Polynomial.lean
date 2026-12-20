import Curvature.Harmonic.DifferenceBounds
import Curvature.Harmonic.DifferenceProducts.Leibniz
import Curvature.Geometry.RicciPolynomial.Degree

/-!
# First differences of the coordinate Ricci polynomial

For `sc:harmonic:ricci-flat-smooth`, Steps 2 and 3. A monomial with n
gradient factors has reciprocal exponent n/6. After one difference this
becomes (n+1)/6. The cutoff always stays on the differenced factor.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology
noncomputable section

namespace Curvature.RicciCoordinates.Difference

private def power (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) * 6⁻¹)⁻¹

private theorem power_zero : power 0 = ⊤ := by simp [power]
private theorem power_one : power 1 = 6 := by simp [power]

private theorem power_two : power 2 = 3 := by
  apply ENNReal.toReal_eq_toReal_iff' (by simp [power]) (by simp) |>.mp
  norm_num [power]

private theorem power_three : power 3 = 2 := by
  apply ENNReal.toReal_eq_toReal_iff' (by simp [power]) (by simp) |>.mp
  norm_num [power]

private theorem power_ge_one {n : ℕ} (hn : n ≤ 3) : 1 ≤ power n := by
  interval_cases n <;> norm_num [power_zero,power_one,power_two,power_three]

private structure FirstBounds (μ : Measure (X 3)) (e : Fin 3) (η : Scalar) (b : ℝ → ℝ)
    (n : ℕ) (u : Scalar) : Prop where
  base : Uniform μ (power n) (fun _ => u)
  shift : Uniform μ (power n) (fun h x => u (x + h • axis e))
  weighted : Controlled μ (power (n+1)) b (fun h x => η x * delta e h 1 u x)

variable {μ : Measure (X 3)} {e : Fin 3} {η : Scalar} {b : ℝ → ℝ} {n s : ℕ}
    {u v : Scalar}

private theorem FirstBounds.mul (hu : FirstBounds μ e η b n u) (hv : FirstBounds μ e η b s v)
    (hn : n + s ≤ 2) : FirstBounds μ e η b (n+s) (fun x => u x * v x) := by
  haveI : ENNReal.HolderTriple (power n) (power s) (power (n+s)) :=
    ⟨by simp [power, add_mul]⟩
  haveI : ENNReal.HolderTriple (power n) (power (s+1)) (power (n+s+1)) :=
    ⟨by simp [power, add_mul, add_assoc]⟩
  haveI : ENNReal.HolderTriple (power (n+1)) (power s) (power (n+s+1)) :=
    ⟨by simp [power, add_mul, add_assoc, add_comm, add_left_comm]⟩
  refine ⟨hu.base.mul hv.base,hu.shift.mul hv.shift,?_⟩
  refine ((hv.weighted.mul_left (r := power (n+s+1)) hu.base).add
    (hu.weighted.mul hv.shift) (power_ge_one (by omega))).congr ?_
  refine .of_forall fun h => .of_forall fun x => ?_
  simp only [delta_succ,delta_zero,diff_mul]
  ring

private theorem first_bounds {m : ℕ} {A : X 3 → Mat 3} {P : X 3 → Jet 3}
    (hA : ∀ i j, FirstBounds μ e η b 0 (fun x => A x i j))
    (hP : ∀ i j k, FirstBounds μ e η b 1 (fun x => P x i j k))
    {f : Mat 3 → Jet 3 → ℝ} (hf : Bidegree m n f) (hn : n ≤ 2) :
    FirstBounds μ e η b n (fun x => f (A x) (P x)) := by
  induction hf with
  | matrix i j => exact hA i j
  | jet i j k => exact hP i j k
  | scale c _ ih =>
    have h := ih hn
    refine ⟨h.base.const_mul c,h.shift.const_mul c,(h.weighted.const_mul c).congr ?_⟩
    exact .of_forall fun h => .of_forall fun x => by dsimp only; rw [delta_const_mul,mul_left_comm]
  | add _ _ h₁ h₂ =>
    have ha := h₁ hn
    have hb := h₂ hn
    refine ⟨ha.base.add hb.base (power_ge_one (by omega)),
      ha.shift.add hb.shift (power_ge_one (by omega)),
      (ha.weighted.add hb.weighted (power_ge_one (by omega))).congr ?_⟩
    exact .of_forall fun h => .of_forall fun x => by dsimp only; rw [delta_add,mul_add]
  | sub _ _ h₁ h₂ =>
    have ha := h₁ hn
    have hb := h₂ hn
    refine ⟨ha.base.sub hb.base (power_ge_one (by omega)),
      ha.shift.sub hb.shift (power_ge_one (by omega)),
      (ha.weighted.sub hb.weighted (power_ge_one (by omega))).congr ?_⟩
    exact .of_forall fun h => .of_forall fun x => by dsimp only; rw [delta_sub,mul_sub]
  | @sum m n f _ ih =>
    refine ⟨Controlled.sum (fun i => (ih i hn).base) (power_ge_one (by omega)),
      Controlled.sum (fun i => (ih i hn).shift) (power_ge_one (by omega)),
      (Controlled.sum (fun i => (ih i hn).weighted) (power_ge_one (by omega))).congr ?_⟩
    exact .of_forall fun h => .of_forall fun x => by dsimp only; rw [delta_sum,Finset.mul_sum]
  | mul _ _ h₁ h₂ => exact (h₁ (by omega)).mul (h₂ (by omega)) hn

/-- Only one difference falls on a factor in each product. The common
factor b occurs once, including when both gradient slots are present. -/
theorem first_quadratic {A : X 3 → Mat 3} {P : X 3 → Jet 3}
    (hA : ∀ i j, Uniform μ ⊤ (fun _ x => A x i j))
    (hTA : ∀ i j, Uniform μ ⊤ (fun h x => A (x + h • axis e) i j))
    (hdA : ∀ i j, Controlled μ 6 b (fun h x => η x * delta e h 1 (fun y => A y i j) x))
    (hP : ∀ i j k, Uniform μ 6 (fun _ x => P x i j k))
    (hTP : ∀ i j k, Uniform μ 6 (fun h x => P (x + h • axis e) i j k))
    (hdP : ∀ i j k, Controlled μ 3 b (fun h x => η x * delta e h 1 (fun y => P y i j k) x))
    (i j : Fin 3) :
    Controlled μ 2 b (fun h x => η x * delta e h 1 (fun y => Q (A y) (P y) i j) x) := by
  have ha (i j : Fin 3) : FirstBounds μ e η b 0 (fun x => A x i j) := by
    constructor
    · rw [power_zero]; exact hA i j
    · rw [power_zero]; exact hTA i j
    · rw [power_one]; exact hdA i j
  have hp (i j k : Fin 3) : FirstBounds μ e η b 1 (fun x => P x i j k) := by
    constructor
    · rw [power_one]; exact hP i j k
    · rw [power_one]; exact hTP i j k
    · rw [power_two]; exact hdP i j k
  rw [← power_three]
  exact (first_bounds ha hp (Q_degree i j) le_rfl).weighted

end Curvature.RicciCoordinates.Difference
