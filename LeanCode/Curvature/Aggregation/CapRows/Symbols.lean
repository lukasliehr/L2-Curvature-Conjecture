import Curvature.Aggregation.CoefficientBounds.ScalarRows
import Curvature.Aggregation.OrientedGram.PairRows
import Curvature.Aggregation.PrefixHeat.Regular
import Curvature.Aggregation.PreparedPair.SecondData
import Curvature.FIO.Face.SourceNorms

/-!
# The rows of the second null adjoint as real symbols

For Lemma `st:fd137-2:basic-rows` and Theorem `st:p1-source:tests`. On a prepared pair the rows
`Cq(NF)U(G)`, `C(LF)U(G)`, `C F U(L'G)`, the trace `C F U(G)` and the temporal commutator
`C F g_t(∇log n,U) L'G` with `C = 1/(λλ'q²)`, `F = f_ω`, `G = f_ω'` are real symbols divided by
`λλ'`. Here `U(g) = d_{P'}g(U)`, because `U = N - sN'` is a screen vector of the second angle. The
first row is a finite sum of normal monomials of the inverse degree one with the entries of `NF` and
`d_{P'}G`.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Aggregation.CapRows

open Angular (Space Sphere)
open CapInputs GeometricRows
open FIO.Face (prefixSource)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (secondRow secondTrace)

/-- The row `(NF)U(G)/q` in the calculus of separated terms. -/
theorem normal_expansion : Ex [scalarEntries 0 .N,scalarEntries 1 .dP] 1 fun x =>
    x.G.normalD x.θ (fun q => x.symbol.f q x.θ) x.q *
      Canonical.screenD x.G.phase x.q x.θ' (fun q => x.symbol.f q x.θ') x.Uv / x.qv :=
  ((ex_q_inv.mul ((ex_normalD 0).mul ((lin_screenD 1).value vec_U))).le (by norm_num)).congr
    fun x => by
      rw [div_eq_inv_mul]
      rfl

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-- The source `G_0` is `Lf`. -/
theorem source_rate {S η : ℝ} (X : SignedPrefix C S η) (r : ℕ) (q : Event) (θ : Sphere) :
    prefixSource X r 0 q θ = X.symbolRate r q θ := by
  rw [prefixSource,zero_mul,add_zero]
  rfl

variable (d : PairDatum C κ)

/-- The symbol `C F g_t(∇log n,U) L'G` of the temporal commutator. -/
def temporalRow (q : Event) (z : Space × Space) : ℂ :=
  (Canonical.cPair d.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ : ℂ) *
    (d.F q (unit z.1) *
      ((d.X.datum.slab.slice q (Canonical.logGrad d.X.datum.slab q)
        (Canonical.U d.phase q (unit z.1) (unit z.2)) : ℝ) : ℂ) *
      diff d.X.time (fun p => d.F p (unit z.2)) q (d.phase.L q (unit z.2)))

/-- `U(g) = d_{P'}g(U)` for a real function at the second angle. -/
def slopeU (g : Event → Sphere → ℝ) (q : Event) (θ θ' : Sphere) : ℝ :=
  Canonical.screenD d.phase q θ' (fun p => g p θ') (Canonical.U d.phase q θ θ')

/-- The rows `(NF)U(G)/q`, `(LF)U(G)/q²`, `F U(L'G)/q²`, `F U(G)/q²` and
`F g_t(∇log n,U) L'G/q²`. -/
def realRow (q : Event) (θ θ' : Sphere) : Fin 5 → ℝ :=
  let F := d.f q θ
  let R (θ : Sphere) := d.X.symbolRate d.pair.r q θ
  let s := Canonical.q d.phase q θ θ'
  ![diff d.X.time (fun p => d.f p θ) q ((0:ℝ),d.X.N q θ) * slopeU d d.f q θ θ' / s,
    R θ * slopeU d d.f q θ θ' / s ^ 2,
    F * slopeU d (d.X.symbolRate d.pair.r) q θ θ' / s ^ 2,
    F * slopeU d d.f q θ θ' / s ^ 2,
    F * (d.X.datum.slab.slice q (Canonical.logGrad d.X.datum.slab q)
      (Canonical.U d.phase q θ θ') * R θ') / s ^ 2]

/-- All rows of the second adjoint and its trace converge absolutely on the product of `dV`, and
of each `dμ_t`, with the frequencies. -/
theorem second_convergent : (∀ i, d.ConvergentRow fun q z => secondRow d.phase d.F d.F q z i) ∧
    d.ConvergentRow (secondTrace d.phase d.F d.F) :=
  ⟨d.pair_bounds.1.rows.2.2.2.2,d.pair_bounds.1.rows.2.2.1⟩

variable {d}

/-- On the caps the symbols of the second adjoint are the real rows over `λλ'`, up to both time
faces. -/
theorem rows_real {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (hz : z ∈ d.caps) :
    secondRow d.phase d.F d.F q z 1 =
      rowSymbol (fun q θ θ' => realRow d q θ θ' 0) q z ∧
    secondRow d.phase d.F d.F q z 2 =
      rowSymbol (fun q θ θ' => realRow d q θ θ' 1) q z ∧
    secondRow d.phase d.F d.F q z 3 =
      rowSymbol (fun q θ θ' => realRow d q θ θ' 2) q z ∧
    secondTrace d.phase d.F d.F q z =
      rowSymbol (fun q θ θ' => realRow d q θ θ' 3) q z ∧
    temporalRow d q z = rowSymbol (fun q θ θ' => realRow d q θ θ' 4) q z := by
  obtain ⟨-,⟨h₁,h₂⟩,-,-,h₃,-⟩ := d.across hq hz
  have hf := PrefixHeat.joint_symbol d.X d.pair.r
  have hr := PrefixHeat.joint_symbolRate d.X d.pair.r
  have hq' : q ∈ Slab.side (Icc 0 d.S) Space := ⟨hq,mem_univ _⟩
  have e₀ {q : Event} (hq' : q ∈ Slab.side (Icc 0 d.S) Space) (g : Event → Sphere → ℝ)
      (hg : d.X.phase.JointFunction g) (θ : Sphere) (v : ℝ × Space) :
      diff d.X.time (fun p => (g p θ : ℂ)) q v = (diff d.X.time (fun p => g p θ) q v : ℂ) :=
    OrientedGram.deriv_real hq'
      (OrientedGram.point_differentiable hq' (OrientedGram.joint_smooth hg θ)) v
  have e := @e₀ q hq'
  have u (g : Event → Sphere → ℝ) : slopeU d g q (unit z.1) (unit z.2) =
      diff d.X.time (fun p => g p (unit z.2)) q
        ((0:ℝ),Canonical.U d.phase q (unit z.1) (unit z.2)) :=
    congrArg (fun v => diff d.X.time (fun p => g p (unit z.2)) q ((0:ℝ),v))
      (Canonical.angle_projections d.phase hq (mem_univ _) (mem_univ _)).2.2.1
  have l₁ : (‖z.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have l₂ : (‖z.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  have l₃ : (Canonical.q d.phase q (unit z.1) (unit z.2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h₃.ne
  let F (θ : Sphere) (p : Event) : ℂ := (d.X.f d.pair.r p θ : ℂ)
  let c₀ : ℂ := (Canonical.cPair d.phase q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ : ℂ)
  let D (g : Event → ℂ) : ℂ := Canonical.pairD d.phase q (unit z.1) (unit z.2) g
  have r₁ (θ : Sphere) : diff d.X.time (F θ) q (d.phase.L q θ) =
      (d.X.symbolRate d.pair.r q θ : ℂ) := e _ hf _ _
  have r₂ : D (F (unit z.2)) = (slopeU d d.f q (unit z.1) (unit z.2) : ℂ) :=
    (e _ hf _ _).trans (congrArg _ (u _).symm)
  have r₃ : D (fun p => diff d.X.time (F (unit z.2)) p (d.phase.L p (unit z.2))) =
      (slopeU d (d.X.symbolRate d.pair.r) q (unit z.1) (unit z.2) : ℂ) := by
    refine Eq.trans ?_ ((e _ hr _ _).trans (congrArg _ (u _).symm))
    exact DFunLike.congr_fun (fderivWithin_congr (fun p hp => e₀ hp _ hf (unit z.2) _)
      (e₀ hq' _ hf (unit z.2) _)) _
  have r₄ : diff d.X.time (F (unit z.1)) q ((0:ℝ),PhaseSlab.normal d.phase q (unit z.1)) =
      (diff d.X.time (fun p => d.f p (unit z.1)) q ((0:ℝ),d.X.N q (unit z.1)) : ℂ) := e _ hf _ _
  have r₅ : c₀ = 1 / ((‖z.1‖ : ℂ) * ‖z.2‖ *
      (Canonical.q d.phase q (unit z.1) (unit z.2) : ℂ) ^ 2) := by
    change ((1 / (‖z.1‖ * ‖z.2‖ * Canonical.q d.phase q (unit z.1) (unit z.2) ^ 2) : ℝ) : ℂ) = _
    push_cast
    rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · change c₀ * ((Canonical.q d.phase q (unit z.1) (unit z.2) : ℂ) *
      diff d.X.time (F (unit z.1)) q ((0:ℝ),PhaseSlab.normal d.phase q (unit z.1)) *
        D (F (unit z.2))) = _
    rw [r₄,r₂,r₅]
    simp only [rowSymbol,realRow,Matrix.cons_val]
    push_cast
    field_simp
  · change c₀ * (diff d.X.time (F (unit z.1)) q (d.phase.L q (unit z.1)) * D (F (unit z.2))) = _
    rw [r₁,r₂,r₅]
    simp only [rowSymbol,realRow,Matrix.cons_val]
    push_cast
    field_simp
  · change c₀ * ((d.f q (unit z.1) : ℂ) *
      D fun p => diff d.X.time (F (unit z.2)) p (d.phase.L p (unit z.2))) = _
    rw [r₃,r₅]
    simp only [rowSymbol,realRow,Matrix.cons_val]
    push_cast
    field_simp
  · change c₀ * ((d.f q (unit z.1) : ℂ) * D (F (unit z.2))) = _
    rw [r₂,r₅]
    simp only [rowSymbol,realRow,Matrix.cons_val]
    push_cast
    field_simp
  · change c₀ * ((d.f q (unit z.1) : ℂ) *
      ((d.X.datum.slab.slice q (Canonical.logGrad d.X.datum.slab q)
        (Canonical.U d.phase q (unit z.1) (unit z.2)) : ℝ) : ℂ) *
          diff d.X.time (F (unit z.2)) q (d.phase.L q (unit z.2))) = _
    rw [r₁,r₅]
    simp only [rowSymbol,realRow,Matrix.cons_val]
    push_cast
    field_simp

end Curvature.Aggregation.CapRows
