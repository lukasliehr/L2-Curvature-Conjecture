import Curvature.Aggregation.GeometricRows.Lines

/-!
# Angular degrees in the compact geometric rows

Lemma `st:fd144-1:geometry-degrees`. The quadratic rows of `λλ'𝕮` are grouped into the six lines
`HD_U`, `J_ΞD_U`, `KD_U`, `-τσ/(hq²)+2Zσ/(hq³)`, `-2χ'(A_U,U)/(hq²)`, `-2zσ/(hq²)+2Ξ'(A_U)/(hq)`.
Each line is the sum of its five columns `S`, `P_k`, `Θ,Θ'`, `α,α'`, `𝔞`. A column is a finite sum
of separated monomials in the two normals times one entry of the class of the line and one entry of
the class of the column. The inverse degree `2a+2b-m` of every monomial is at most the number in the
table. A dash means that the column vanishes.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open CapInputs
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (K U Xi Z acceleration chi coefH coefJ divU q sigma sinSq z)
open Optical.PhaseSlab (tau)

/-- The lines of the table. -/
inductive Line
  | H | J | K | scalar | second | torsion
  deriving DecidableEq, Fintype

namespace Line

/-- The entries of the factor of a line at one angle or outside. -/
def entries : Line → Set Entry
  | H => shearEntries
  | J => torsionEntries
  | K => outsideClass .k
  | scalar => shearEntries
  | second => fieldClass 1 .chi
  | torsion => torsionEntries

/-- The table of the inverse degrees. A dash is `none`. -/
def degree : Line → Column → Option ℤ
  | H, .shear => some 4
  | H, .second => some 3
  | H, .theta => some 2
  | H, .alpha => some 3
  | H, .lapse => some 3
  | J, .shear => some 3
  | J, .second => some 2
  | J, .theta => some 1
  | J, .alpha => some 2
  | J, .lapse => some 2
  | K, .shear => some 2
  | K, .second => some 1
  | K, .theta => some 0
  | K, .alpha => some 1
  | K, .lapse => some 1
  | scalar, .shear => some 4
  | scalar, .second => some 3
  | scalar, .theta => some 2
  | scalar, .alpha => some 3
  | scalar, .lapse => none
  | second, .shear => some 4
  | second, .second => some 3
  | second, .theta => some 2
  | second, .alpha => some 3
  | second, .lapse => none
  | torsion, .shear => some 3
  | torsion, .second => some 2
  | torsion, .theta => some 1
  | torsion, .alpha => some 2
  | torsion, .lapse => none

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Line → M) :
    ∑ l, f l = f H + f J + f K + f scalar + f second + f torsion := by
  have h : (Finset.univ : Finset Line) = {H,J,K,scalar,second,torsion} := rfl
  rw [h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [add_assoc]

end Line

namespace PairPoint

variable (x : PairPoint)

/-- The value of a line. -/
def line : Line → ℝ
  | .H => coefH x.G.phase x.q x.θ x.θ' * divU x.G.phase x.q x.θ x.θ'
  | .J => coefJ x.G.phase x.q x.θ x.θ' * divU x.G.phase x.q x.θ x.θ'
  | .K => K x.G.phase x.q x.θ' * divU x.G.phase x.q x.θ x.θ'
  | .scalar => -(tau x.G.phase x.q x.θ * sigma x.G.phase x.q x.θ x.θ' / (x.hv * x.qv ^ 2)) +
      2 * Z x.G.phase x.q x.θ x.θ' * sigma x.G.phase x.q x.θ x.θ' / (x.hv * x.qv ^ 3)
  | .second => -(2 * chi x.G.phase x.q x.θ' (acceleration x.G.phase x.q x.θ x.θ') x.Uv /
      (x.hv * x.qv ^ 2))
  | .torsion => -(2 * z x.G.phase x.q x.θ x.θ' * sigma x.G.phase x.q x.θ x.θ' /
      (x.hv * x.qv ^ 2)) +
        2 * Xi x.G.phase x.q x.θ' (acceleration x.G.phase x.q x.θ x.θ') / (x.hv * x.qv)

/-- The part of a line in one column. -/
def cell : Line → Column → ℝ
  | .H, c => coefH x.G.phase x.q x.θ x.θ' * x.divPart c
  | .J, c => coefJ x.G.phase x.q x.θ x.θ' * x.divPart c
  | .K, c => K x.G.phase x.q x.θ' * x.divPart c
  | .scalar, c => -(tau x.G.phase x.q x.θ * x.sigmaPart c / (x.hv * x.qv ^ 2)) +
      2 * Z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 3)
  | .second, c => -(2 * chi x.G.phase x.q x.θ' (x.accPart c) x.Uv / (x.hv * x.qv ^ 2))
  | .torsion, c => -(2 * z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 2)) +
      2 * Xi x.G.phase x.q x.θ' (x.accPart c) / (x.hv * x.qv)

/-- The six lines are the nine quadratic rows. -/
theorem rows_lines : ∑ i, quadraticRow x.G.phase x.q x.θ x.θ' i = ∑ l, x.line l := by
  rw [Line.sum_eq]
  simp only [quadraticRow,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    Matrix.cons_val_zero,Matrix.cons_val_succ,line,coefH,coefJ]
  simp only [hv,qv,Uv]
  ring

/-- Every line is the sum of its columns. -/
theorem line_cells (l : Line) : x.line l = ∑ c, x.cell l c := by
  cases l
  · simp only [line,cell,x.divU_sum,Finset.mul_sum]
  · simp only [line,cell,x.divU_sum,Finset.mul_sum]
  · simp only [line,cell,x.divU_sum,Finset.mul_sum]
  · simp only [line,cell,x.sigma_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
  · simp only [line,cell,x.acceleration_sum,map_sum,sum_apply,Finset.mul_sum,Finset.sum_div,
      Finset.sum_neg_distrib]
  · simp only [line,cell,x.sigma_sum,x.acceleration_sum,map_sum,Finset.mul_sum,Finset.sum_div,
      Finset.sum_add_distrib,Finset.sum_neg_distrib]

/-- A dash means no contribution. -/
theorem cell_none {l : Line} {c : Column} (h : l.degree c = none) : x.cell l c = 0 := by
  cases l <;> cases c <;> first
    | exact absurd h (Option.some_ne_none _)
    | simp only [cell,sigmaPart,accPart,mul_zero,zero_div,neg_zero,add_zero,map_zero,zero_apply]

end PairPoint

/-- The factor of `σ` in the fourth line. -/
private theorem scalar_degree (c : Column) :
    Ex [shearEntries,c.entries] (c.degree + 2) fun x => x.cell .scalar c := by
  have h₁ := ((ex_q_inv.mul (ex_h_inv.mul line_tau)).neg.widen (subset_union_left :
    _ ⊆ shearEntries)).mul (sigma_degree c)
  have h₂ := (((ex_q_inv.mul (ex_h_inv.mul line_Z)).smul 2).widen (subset_union_right :
    _ ⊆ shearEntries)).mul (sigma_degree c)
  refine ((h₁.add h₂).le (by linarith)).congr fun x => ?_
  change -(tau x.G.phase x.q x.θ * x.sigmaPart c / (x.hv * x.qv ^ 2)) +
      2 * Z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 3) =
    -(x.qv⁻¹ * (x.hv⁻¹ * (tau x.G.phase x.q x.θ / x.qv))) * x.sigmaPart c +
      2 * (x.qv⁻¹ * (x.hv⁻¹ * (Z x.G.phase x.q x.θ x.θ' / x.qv ^ 2))) * x.sigmaPart c
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem second_degree (c : Column) :
    Ex [fieldClass 1 .chi,c.entries] (c.degree + 2) fun x => x.cell .second c := by
  have h := ((ex_h_inv.mul (ex_q_inv.mul (ex_q_inv.mul
    ((form_chi 1).value (acceleration_degree c) vec_U)))).smul 2).neg
  refine (h.le (by linarith)).congr fun x => ?_
  change -(2 * x.chiv 1 (x.accPart c) x.Uv / (x.hv * x.qv ^ 2)) =
    -(2 * (x.hv⁻¹ * (x.qv⁻¹ * (x.qv⁻¹ * x.chiv 1 (x.accPart c) x.Uv))))
  simp only [div_eq_mul_inv,mul_inv,sq]
  ring

private theorem torsion_degree (c : Column) :
    Ex [torsionEntries,c.entries] (c.degree + 1) fun x => x.cell .torsion c := by
  have h₁ := (ex_q_inv.mul (ex_h_inv.mul line_z)).neg.mul (sigma_degree c)
  have h₂ := (ex_h_inv.mul (ex_q_inv.mul (lin_Xi.value (acceleration_degree c)))).smul 2
  refine ((h₁.le (by linarith)).add (h₂.le (by linarith))).congr fun x => ?_
  change -(2 * z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 2)) +
      2 * Xi x.G.phase x.q x.θ' (x.accPart c) / (x.hv * x.qv) =
    -(x.qv⁻¹ * (x.hv⁻¹ * (2 * z x.G.phase x.q x.θ x.θ' / x.qv))) * x.sigmaPart c +
      2 * (x.hv⁻¹ * (x.qv⁻¹ * Xi x.G.phase x.q x.θ' (x.accPart c)))
  simp only [div_eq_mul_inv,mul_inv,sq]
  ring

/-- The entries of the table. -/
theorem cell_degree {l : Line} {c : Column} {d : ℤ} (h : l.degree c = some d) :
    Ex [l.entries,c.entries] d fun x => x.cell l c := by
  have hH := line_H.mul (divU_degree c)
  have hJ := line_z.mul (divU_degree c)
  have hK := ex_K.mul (divU_degree c)
  have h₁ := scalar_degree c
  have h₂ := second_degree c
  have h₃ := torsion_degree c
  cases l <;> cases c <;> first
    | exact absurd h.symm (Option.some_ne_none _)
    | (obtain rfl := Option.some.inj h
       first
        | exact hH.le (by norm_num [Column.degree])
        | exact hJ.le (by norm_num [Column.degree])
        | exact hK.le (by norm_num [Column.degree])
        | exact h₁.le (by norm_num [Column.degree])
        | exact h₂.le (by norm_num [Column.degree])
        | exact h₃.le (by norm_num [Column.degree]))

/-- **Lemma** `st:fd144-1:geometry-degrees`. The sum of the quadratic rows is the sum of the cells
of the table. A cell with a dash vanishes. Every other cell is a finite sum of separated normal
monomials of the given inverse degree, multiplied by one entry of the line and one of the column. -/
theorem geometry_degrees :
    (∀ x : PairPoint, ∑ i, quadraticRow x.G.phase x.q x.θ x.θ' i = ∑ l, x.line l ∧
      ∀ l, x.line l = ∑ c, x.cell l c) ∧
    ∀ (l : Line) (c : Column), (l.degree c = none → ∀ x : PairPoint, x.cell l c = 0) ∧
      ∀ d, l.degree c = some d → Ex [l.entries,c.entries] d fun x => x.cell l c :=
  ⟨fun x => ⟨x.rows_lines,x.line_cells⟩,
    fun _ _ => ⟨fun h x => x.cell_none h,fun _ h => cell_degree h⟩⟩

end Curvature.Aggregation.GeometricRows
