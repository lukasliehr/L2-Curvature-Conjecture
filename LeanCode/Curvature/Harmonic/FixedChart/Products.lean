import Curvature.Harmonic.FixedChart.Limit
import Mathlib.MeasureTheory.Function.Holder

/-!
# Continuity of the harmonic-coordinate contractions

For `sc:harmonic:strong-fixed-chart` the inverse matrices converge in L∞,
the first derivatives in L⁴ and the ordered Hessians in L². Hölder's
continuous bilinear map acts on Lᵖ classes. All conclusions identify the
pointwise products of the given representatives.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart
open RicciCoordinates

variable {μ : Measure Point} {p q r : ℝ≥0∞}

namespace Strong

section Linear
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [Fact (1 ≤ p)]
    {f g : ℕ → Point → E} {u v : Point → E}

theorem add (hf : Strong μ p f u) (hg : Strong μ p g v) :
    Strong μ p (fun n x => f n x + g n x) (fun x => u x + v x) := by
  refine ⟨fun n => (hf.mem n).add (hg.mem n), hf.limit.add hg.limit, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => f n + g n)
    (fun n => (hf.mem n).add (hg.mem n)) (u + v) (hf.limit.add hg.limit)).mp
  exact hf.tends_toLp.add hg.tends_toLp

theorem sub (hf : Strong μ p f u) (hg : Strong μ p g v) :
    Strong μ p (fun n x => f n x - g n x) (fun x => u x - v x) := by
  refine ⟨fun n => (hf.mem n).sub (hg.mem n), hf.limit.sub hg.limit, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => f n - g n)
    (fun n => (hf.mem n).sub (hg.mem n)) (u - v) (hf.limit.sub hg.limit)).mp
  exact hf.tends_toLp.sub hg.tends_toLp

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℕ → Point → E} {u : ι → Point → E}
    (hf : ∀ i, Strong μ p (f i) (u i)) :
    Strong μ p (fun n x => ∑ i, f i n x) (fun x => ∑ i, u i x) := by
  classical
  suffices ∀ s : Finset ι, Strong μ p (fun n x => ∑ i ∈ s, f i n x)
      (fun x => ∑ i ∈ s, u i x) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ => MemLp.zero .., MemLp.zero .., by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem comp (hf : Strong μ p f u) (L : E →L[ℝ] F) :
    Strong μ p (fun n x => L (f n x)) (fun x => L (u x)) := by
  refine ⟨fun n => (hf.mem n).continuousLinearMap_comp L, hf.limit.continuousLinearMap_comp L, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => (hf.mem n).continuousLinearMap_comp L) _ (hf.limit.continuousLinearMap_comp L)).mp
  exact ((L.compLpL p μ).continuous.tendsto _).comp hf.tends_toLp

theorem const_smul (hf : Strong μ p f u) (c : ℝ) :
    Strong μ p (fun n x => c • f n x) (fun x => c • u x) :=
  hf.comp ((ContinuousLinearMap.lsmul ℝ ℝ) c)

end Linear

section Scalar
variable [Fact (1 ≤ p)] {f g : ℕ → Point → ℝ} {u v : Point → ℝ}

theorem const_mul (hf : Strong μ p f u) (c : ℝ) :
    Strong μ p (fun n x => c * f n x) (fun x => c * u x) :=
  hf.const_smul c

theorem mul [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (hf : Strong μ p f u) (hg : Strong μ q g v) :
    Strong μ r (fun n x => f n x * g n x) (fun x => u x * v x) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  have he {φ ψ : Point → ℝ} (hφ : MemLp φ p μ) (hψ : MemLp ψ q μ) :
      (hψ.mul' (r := r) hφ).toLp _ = B.holderL μ p q r (hφ.toLp _) (hψ.toLp _) := by
    refine Lp.ext ((hψ.mul' (r := r) hφ).coeFn_toLp.trans ?_)
    exact (hφ.coeFn_toLp.mul hψ.coeFn_toLp).symm.trans (B.coeFn_holder (r := r) _ _).symm
  refine ⟨fun n => (hg.mem n).mul' (hf.mem n), hg.limit.mul' hf.limit, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => (hg.mem n).mul' (r := r) (hf.mem n)) _ (hg.limit.mul' hf.limit)).mp
  have ht := ((B.holderL μ p q r).continuous₂.tendsto _).comp
    (hf.tends_toLp.prodMk_nhds hg.tends_toLp)
  rw [he hf.limit hg.limit]
  exact ht.congr fun n => (he (hf.mem n) (hg.mem n)).symm

end Scalar

variable {A : ℕ → MetricField} {a : MetricField} {P : ℕ → Point → Grad} {U : Point → Grad}
    {T : ℕ → Point → Hess} {V : Point → Hess}

theorem entry [Fact (1 ≤ p)] (hA : Strong μ p A a) (i j : Fin 3) :
    Strong μ p (fun n x => A n x i j) (fun x => a x i j) :=
  hA.comp (coord i j)

/-- Reassemble the entries in the Frobenius norm. -/
theorem matrix [Fact (1 ≤ p)]
    (hA : ∀ i j, Strong μ p (fun n x => A n x i j) (fun x => a x i j)) :
    Strong μ p A a := by
  have h := Strong.sum fun i => Strong.sum fun j =>
    (hA i j).comp (ContinuousLinearMap.toSpanSingleton ℝ (Matrix.single i j (1:ℝ)))
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, Matrix.smul_single, smul_eq_mul, mul_one,
    ← Matrix.matrix_eq_sum_single] using h

theorem grad_entry [Fact (1 ≤ p)] (hP : Strong μ p P U) (k i j : Fin 3) :
    Strong μ p (fun n x => P n x k i j) (fun x => U x k i j) :=
  (hP.comp (PiLp.proj 2 (fun _ : Fin 3 => Mat 3) k)).entry i j

theorem hess_entry [Fact (1 ≤ p)] (hT : Strong μ p T V) (k l i j : Fin 3) :
    Strong μ p (fun n x => T n x k l i j) (fun x => V x k l i j) :=
  (hT.comp (PiLp.proj 2 (fun _ : Fin 3 => Grad) k)).grad_entry l i j

/-- Reciprocal exponents add under multiplication. Only the degree in
first derivatives contributes, since the matrix entries are in L∞. -/
private def exponent (b : ℕ) : ℝ≥0∞ := ((b : ℝ≥0∞) * 4⁻¹)⁻¹

private theorem exponent_two : exponent 2 = 2 := by
  apply (ENNReal.toReal_eq_toReal_iff' (by simp [exponent]) (by simp)).mp
  norm_num [exponent]

private theorem exponent_ge {b : ℕ} (hb : b ≤ 2) : Fact (1 ≤ exponent b) := by
  constructor
  interval_cases b
  · simp [exponent]
  · simp [exponent]
  · rw [exponent_two]
    norm_num

private theorem monomial (hA : Strong μ ⊤ A a) (hP : Strong μ 4 P U)
    {s b : ℕ} {f : Mat 3 → Jet 3 → ℝ} (hf : Bidegree s b f) (hb : b ≤ 2) :
    Strong μ (exponent b) (fun n x => f (A n x) (fun i => P n x i))
      (fun x => f (a x) (fun i => U x i)) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  induction hf with
  | matrix i j => simpa [exponent] using hA.entry i j
  | jet k i j => simpa [exponent] using hP.grad_entry k i j
  | scale c _ ih =>
    haveI := exponent_ge hb
    exact (ih hb).const_mul c
  | add _ _ h₁ h₂ =>
    haveI := exponent_ge hb
    exact (h₁ hb).add (h₂ hb)
  | sub _ _ h₁ h₂ =>
    haveI := exponent_ge hb
    exact (h₁ hb).sub (h₂ hb)
  | sum _ ih =>
    haveI := exponent_ge hb
    exact Strong.sum fun i => ih i hb
  | @mul _ j _ k _ _ _ _ h₁ h₂ =>
    have hj : j ≤ 2 := by omega
    have hk : k ≤ 2 := by omega
    haveI := exponent_ge hj
    haveI := exponent_ge hk
    haveI := exponent_ge hb
    haveI : ENNReal.HolderTriple (exponent j) (exponent k) (exponent (j+k)) :=
      ⟨by simp [exponent, add_mul]⟩
    exact (h₁ hj).mul (h₂ hk)

theorem quadratic (hA : Strong μ ⊤ A a) (hP : Strong μ 4 P U) :
    Strong μ 2 (fun n x => Q (A n x) (fun i => P n x i))
      (fun x => Q (a x) (fun i => U x i)) := by
  refine Strong.matrix fun i j => ?_
  simpa only [exponent_two] using monomial hA hP (Q_degree i j) le_rfl

theorem gauge (hA : Strong μ ⊤ A a) (hP : Strong μ 4 P U) (j : Fin 3) :
    Strong μ 4 (fun n x => contractionGauge (A n x) (fun i => P n x i) j)
      (fun x => contractionGauge (a x) (fun i => U x i) j) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact Strong.sum fun k => Strong.sum fun l => (hA.entry k l).mul
    ((hP.grad_entry k l j).sub ((hP.grad_entry j k l).const_mul (1/2)))

theorem principal (hA : Strong μ ⊤ A a) (hT : Strong μ 2 T V) :
    Strong μ 2
      (fun n x => Matrix.of (RicciCoordinates.principal (A n x) (fun i j => T n x i j)))
      (fun x => Matrix.of (RicciCoordinates.principal (a x) (fun i j => V x i j))) := by
  refine Strong.matrix fun i j => ?_
  exact Strong.sum fun k => Strong.sum fun l => (hA.entry k l).mul (hT.hess_entry k l i j)

end Strong
end Curvature.Harmonic.FixedChart
