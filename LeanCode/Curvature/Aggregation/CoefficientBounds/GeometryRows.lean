import Curvature.Aggregation.CoefficientBounds.QuadraticRows
import Curvature.Aggregation.GeometricRows.Degrees

/-!
# Bounds for the compact geometric rows

Lemma `st:fd144-1:geometry-rows`. The quadratic rows of the canonical coefficient are split into the
five columns `S`, `P_k`, `Θ,Θ'`, `α,α'`, `𝔞` as in the table of Lemma `st:fd144-1:geometry-degrees`,
and further into separated normal monomials with one entry of the row and one of the column. The
inverse degree four occurs only for `τ, χ'` in the row and `χ, χ'` in the column `S = χ-χ'`, all
other degrees are at most three. Hence every monomial, every cell of the table, every row and every
line of it, multiplied by `ff'/(λλ')`, has an absolutely convergent pairing of modulus at most
`CEr⁻³`.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open GeometricRows
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (K Xi Z chi z)
open Optical.NormalData (Event)
open Optical.PhaseSlab (tau)
open TransportCap (SliceFrame)

/-! ### The classes of the table -/

theorem line_entries (l : Line) : l.entries ⊆ quadraticEntries := by
  cases l
  · exact union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp))
  · exact union_subset (fieldClass_pair 1 (by simp)) (fieldClass_pair 1 (by simp))
  · exact outsideClass_pair (mem_univ _)
  · exact union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp))
  · exact fieldClass_pair 1 (by simp)
  · exact union_subset (fieldClass_pair 1 (by simp)) (fieldClass_pair 1 (by simp))

theorem column_entries (c : Column) : c.entries ⊆ quadraticEntries := by
  cases c
  · exact union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp))
  · exact outsideClass_pair (mem_univ _)
  · exact union_subset (union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp)))
      (outsideClass_pair (mem_univ _))
  · exact union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp))
  · exact outsideClass_pair (mem_univ _)

/-- The inverse degree four occurs only for two coefficients from `τ, χ`. -/
theorem table_degree {l : Line} {c : Column} {d : ℤ} (h : l.degree c = some d) :
    d ≤ 3 ∨ d ≤ 4 ∧ l.entries ⊆ smoothEntries ∧ c.entries ⊆ smoothEntries := by
  have h₁ : shearEntries ⊆ smoothEntries :=
    union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp))
  have h₂ : fieldClass 1 .chi ⊆ smoothEntries := fieldClass_pair 1 (by simp)
  have h₃ : Column.shear.entries ⊆ smoothEntries :=
    union_subset (fieldClass_pair 0 (by simp)) (fieldClass_pair 1 (by simp))
  cases l <;> cases c <;> first
    | exact absurd h.symm (Option.some_ne_none _)
    | (obtain rfl := Option.some.inj h
       first
        | exact .inl (by omega)
        | exact .inr ⟨by omega,h₁,h₃⟩
        | exact .inr ⟨by omega,h₂,h₃⟩)

/-- A function with a finite expansion in the entries and with the inverse degree of a cell of the
table. -/
theorem table_bound (κ : GeometryConstants) (Kg : ℝ) {l : Line} {c : Column} {d : ℤ}
    (h : l.degree c = some d) {f : PairPoint → ℝ} (hf : Ex [l.entries,c.entries] d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G), P.RowBound C f :=
  expansion_bound κ Kg (line_entries l) (column_entries c) (table_degree h) hf

/-! ### The rows by columns -/

/-- The parts of the nine quadratic rows in one column. -/
def rowCell (x : PairPoint) (c : Column) : Fin 9 → ℝ :=
  ![-(tau x.G.phase x.q x.θ * x.sigmaPart c / (x.hv * x.qv ^ 2)),
    2 * Z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 3),
    -(2 * chi x.G.phase x.q x.θ' (x.accPart c) x.Uv / (x.hv * x.qv ^ 2)),
    -(2 * z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 2)),
    2 * Xi x.G.phase x.q x.θ' (x.accPart c) / (x.hv * x.qv),
    tau x.G.phase x.q x.θ * x.divPart c / x.qv,
    -(Z x.G.phase x.q x.θ x.θ' * x.divPart c / x.qv ^ 2),
    2 * z x.G.phase x.q x.θ x.θ' * x.divPart c / x.qv,
    K x.G.phase x.q x.θ' * x.divPart c]

/-- The line of the table which contains a row. -/
def rowLine : Fin 9 → Line := ![.scalar,.scalar,.second,.torsion,.torsion,.H,.H,.J,.K]

/-- Every quadratic row is the sum of its parts in the columns. -/
theorem row_cells (x : PairPoint) (i : Fin 9) :
    quadraticRow x.G.phase x.q x.θ x.θ' i = ∑ c, rowCell x c i := by
  fin_cases i
  · change -(tau x.G.phase x.q x.θ * Canonical.sigma x.G.phase x.q x.θ x.θ' /
      (x.hv * x.qv ^ 2)) = ∑ c, -(tau x.G.phase x.q x.θ * x.sigmaPart c / (x.hv * x.qv ^ 2))
    rw [x.sigma_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_neg_distrib]
  · change 2 * Z x.G.phase x.q x.θ x.θ' * Canonical.sigma x.G.phase x.q x.θ x.θ' /
      (x.hv * x.qv ^ 3) = ∑ c, 2 * Z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 3)
    rw [x.sigma_sum,Finset.mul_sum,Finset.sum_div]
  · change -(2 * chi x.G.phase x.q x.θ' (Canonical.acceleration x.G.phase x.q x.θ x.θ') x.Uv /
      (x.hv * x.qv ^ 2)) =
        ∑ c, -(2 * chi x.G.phase x.q x.θ' (x.accPart c) x.Uv / (x.hv * x.qv ^ 2))
    rw [x.acceleration_sum,map_sum,sum_apply,Finset.mul_sum,Finset.sum_div,Finset.sum_neg_distrib]
  · change -(2 * z x.G.phase x.q x.θ x.θ' * Canonical.sigma x.G.phase x.q x.θ x.θ' /
      (x.hv * x.qv ^ 2)) =
        ∑ c, -(2 * z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 2))
    rw [x.sigma_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_neg_distrib]
  · change 2 * Xi x.G.phase x.q x.θ' (Canonical.acceleration x.G.phase x.q x.θ x.θ') /
      (x.hv * x.qv) = ∑ c, 2 * Xi x.G.phase x.q x.θ' (x.accPart c) / (x.hv * x.qv)
    rw [x.acceleration_sum,map_sum,Finset.mul_sum,Finset.sum_div]
  · change tau x.G.phase x.q x.θ * Canonical.divU x.G.phase x.q x.θ x.θ' / x.qv =
      ∑ c, tau x.G.phase x.q x.θ * x.divPart c / x.qv
    rw [x.divU_sum,Finset.mul_sum,Finset.sum_div]
  · change -(Z x.G.phase x.q x.θ x.θ' * Canonical.divU x.G.phase x.q x.θ x.θ' / x.qv ^ 2) =
      ∑ c, -(Z x.G.phase x.q x.θ x.θ' * x.divPart c / x.qv ^ 2)
    rw [x.divU_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_neg_distrib]
  · change 2 * z x.G.phase x.q x.θ x.θ' * Canonical.divU x.G.phase x.q x.θ x.θ' / x.qv =
      ∑ c, 2 * z x.G.phase x.q x.θ x.θ' * x.divPart c / x.qv
    rw [x.divU_sum,Finset.mul_sum,Finset.sum_div]
  · change K x.G.phase x.q x.θ' * Canonical.divU x.G.phase x.q x.θ x.θ' =
      ∑ c, K x.G.phase x.q x.θ' * x.divPart c
    rw [x.divU_sum,Finset.mul_sum]

/-- The part of a row in a column with a dash vanishes. -/
theorem rowCell_none {i : Fin 9} {c : Column} (h : (rowLine i).degree c = none) (x : PairPoint) :
    rowCell x c i = 0 := by
  fin_cases i <;> cases c <;> first
    | exact absurd h (Option.some_ne_none _)
    | simp [rowCell,PairPoint.sigmaPart,PairPoint.accPart]

/-- The part of a row in a column is a finite sum of separated monomials with the entries and the
inverse degree of the cell of the table. -/
theorem rowCell_degree {i : Fin 9} {c : Column} {d : ℤ} (h : (rowLine i).degree c = some d) :
    Ex [(rowLine i).entries,c.entries] d fun x => rowCell x c i := by
  have hs := sigma_degree c
  have ha := acceleration_degree c
  have hd := divU_degree c
  have b₀ := ((ex_q_inv.mul (ex_h_inv.mul line_tau)).neg.widen (subset_union_left :
    _ ⊆ shearEntries)).mul hs
  have b₁ := (((ex_q_inv.mul (ex_h_inv.mul line_Z)).smul 2).widen (subset_union_right :
    _ ⊆ shearEntries)).mul hs
  have b₂ := ((ex_h_inv.mul (ex_q_inv.mul (ex_q_inv.mul
    ((form_chi 1).value ha vec_U)))).smul 2).neg
  have b₃ := (ex_q_inv.mul (ex_h_inv.mul line_z)).neg.mul hs
  have b₄ := (ex_h_inv.mul (ex_q_inv.mul (lin_Xi.value ha))).smul 2
  have b₅ := (line_tau.widen (subset_union_left : _ ⊆ shearEntries)).mul hd
  have b₆ := (line_Z.neg.widen (subset_union_right : _ ⊆ shearEntries)).mul hd
  have b₇ := line_z.mul hd
  have b₈ := ex_K.mul hd
  have e : (![2,2,2,1,1,2,2,1,0] : Fin 9 → ℤ) i + c.degree = d := by
    fin_cases i <;> cases c <;> first
      | exact absurd h.symm (Option.some_ne_none _)
      | (obtain rfl := Option.some.inj h
         rfl)
  fin_cases i
  · refine (b₀.le ?_).congr fun x => ?_
    · change (2:ℤ) + c.degree = d at e
      linarith
    · change -(tau x.G.phase x.q x.θ * x.sigmaPart c / (x.hv * x.qv ^ 2)) =
        -(x.qv⁻¹ * (x.hv⁻¹ * (tau x.G.phase x.q x.θ / x.qv))) * x.sigmaPart c
      simp only [div_eq_mul_inv,mul_inv,sq]
      ring
  · refine (b₁.le ?_).congr fun x => ?_
    · change (2:ℤ) + c.degree = d at e
      linarith
    · change 2 * Z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 3) =
        2 * (x.qv⁻¹ * (x.hv⁻¹ * (Z x.G.phase x.q x.θ x.θ' / x.qv ^ 2))) * x.sigmaPart c
      simp only [div_eq_mul_inv,mul_inv]
      ring
  · refine (b₂.le ?_).congr fun x => ?_
    · change (2:ℤ) + c.degree = d at e
      linarith
    · change -(2 * x.chiv 1 (x.accPart c) x.Uv / (x.hv * x.qv ^ 2)) =
        -(2 * (x.hv⁻¹ * (x.qv⁻¹ * (x.qv⁻¹ * x.chiv 1 (x.accPart c) x.Uv))))
      simp only [div_eq_mul_inv,mul_inv,sq]
      ring
  · refine (b₃.le ?_).congr fun x => ?_
    · change (1:ℤ) + c.degree = d at e
      linarith
    · change -(2 * z x.G.phase x.q x.θ x.θ' * x.sigmaPart c / (x.hv * x.qv ^ 2)) =
        -(x.qv⁻¹ * (x.hv⁻¹ * (2 * z x.G.phase x.q x.θ x.θ' / x.qv))) * x.sigmaPart c
      simp only [div_eq_mul_inv,mul_inv,sq]
      ring
  · refine (b₄.le ?_).congr fun x => ?_
    · change (1:ℤ) + c.degree = d at e
      linarith
    · change 2 * Xi x.G.phase x.q x.θ' (x.accPart c) / (x.hv * x.qv) =
        2 * (x.hv⁻¹ * (x.qv⁻¹ * Xi x.G.phase x.q x.θ' (x.accPart c)))
      simp only [div_eq_mul_inv,mul_inv]
      ring
  · refine (b₅.le ?_).congr fun x => ?_
    · change (2:ℤ) + c.degree = d at e
      linarith
    · change tau x.G.phase x.q x.θ * x.divPart c / x.qv =
        tau x.G.phase x.q x.θ / x.qv * x.divPart c
      ring
  · refine (b₆.le ?_).congr fun x => ?_
    · change (2:ℤ) + c.degree = d at e
      linarith
    · change -(Z x.G.phase x.q x.θ x.θ' * x.divPart c / x.qv ^ 2) =
        -(Z x.G.phase x.q x.θ x.θ' / x.qv ^ 2) * x.divPart c
      ring
  · refine (b₇.le ?_).congr fun x => ?_
    · change (1:ℤ) + c.degree = d at e
      linarith
    · change 2 * z x.G.phase x.q x.θ x.θ' * x.divPart c / x.qv =
        2 * z x.G.phase x.q x.θ x.θ' / x.qv * x.divPart c
      ring
  · refine b₈.le ?_
    change (0:ℤ) + c.degree = d at e
    linarith

/-! ### The bounds -/

/-- The part of a row in a column. -/
theorem rowCell_bound (κ : GeometryConstants) (Kg : ℝ) (i : Fin 9) (c : Column) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      P.RowBound C fun x => rowCell x c i := by
  cases h : (rowLine i).degree c with
  | none =>
    refine ⟨0,le_rfl,fun P => ?_⟩
    rw [funext (rowCell_none h)]
    exact .zero
  | some d => exact table_bound κ Kg h (rowCell_degree h)

/-- A cell of the table. -/
theorem cell_bound (κ : GeometryConstants) (Kg : ℝ) (l : Line) (c : Column) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      P.RowBound C fun x => x.cell l c := by
  cases h : l.degree c with
  | none =>
    refine ⟨0,le_rfl,fun P => ?_⟩
    rw [funext fun x : PairPoint => x.cell_none h]
    exact .zero
  | some d => exact table_bound κ Kg h (cell_degree h)

/-- A finite list of separated monomials with the entries and the inverse degrees of the table. -/
theorem monomial_bound (κ : GeometryConstants) (Kg : ℝ) (L : List (Term Entry))
    (hL : ∀ t ∈ L, ∃ (l : Line) (c : Column) (d : ℤ), l.degree c = some d ∧
      List.Forall₂ (· ∈ ·) t.entries [l.entries,c.entries] ∧ t.degree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      ∀ t ∈ L, P.RowBound C (t.eval normals Entry.value) := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun P t ht => absurd ht List.not_mem_nil⟩
  | cons t L ih =>
    obtain ⟨C,hC,h₁⟩ := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    obtain ⟨l,c,d,h,ht,hd⟩ := hL t List.mem_cons_self
    obtain ⟨C',hC',h₂⟩ := table_bound κ Kg h (Expands.single t ht hd fun _ => rfl)
    refine ⟨C + C',add_nonneg hC hC',fun P u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (h₂ P).mono (le_add_of_nonneg_left hC)
    · exact (h₁ P u hu).mono (le_add_of_nonneg_right hC')

/-- The pairing of a quadratic row of the canonical coefficient. -/
theorem GeometryPair.RowBound.quadratic {κ : GeometryConstants} {S Kg : ℝ} {G : ChartedSlab S Kg}
    {P : GeometryPair κ G} {C : ℝ} {i : Fin 9}
    (h : P.RowBound C fun x => quadraticRow x.G.phase x.q x.θ x.θ' i) :
    ‖P.pairing G.dV (quadraticSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
      C * P.E * P.r ^ (-3:ℤ) := by
  have h₁ := h P.frame
  have h₂ (q : Event) (hq : q.1 ∈ Icc 0 S) (z : Space × Space)
      (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
      P.summand P.frame (fun x => quadraticRow x.G.phase x.q x.θ x.θ' i) q z =
        quadraticSymbol G.phase P.symbol.f P.symbol.f i q z :=
    congrArg (fun r : ℝ => ((r / (‖z.1‖ * ‖z.2‖) : ℝ) : ℂ))
      (P.capValue_eq P.frame _ hq hz.1.2 hz.2.2)
  exact (congrArg norm (GeometryPair.symbol_congr h₂ h₁.1).2).trans_le h₁.2

/-- **Lemma `st:fd144-1:geometry-rows`.** The quadratic rows of the canonical coefficient, the lines
and the cells of the table of Lemma `st:fd144-1:geometry-degrees`, the parts of the rows in the
columns and the separated monomials of any finite expansion with the entries and the degrees of the
table are multiplied by `ff'/(λλ')`. Their pairings converge absolutely and have the modulus at most
`CEr⁻³`. The constant is fixed before the slab and the cap pair. -/
theorem geometry_rows (κ : GeometryConstants) (Kg : ℝ) (L : List (Term Entry))
    (hL : ∀ t ∈ L, ∃ (l : Line) (c : Column) (d : ℤ), l.degree c = some d ∧
      List.Forall₂ (· ∈ ·) t.entries [l.entries,c.entries] ∧ t.degree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      (∀ i, ‖P.pairing G.dV (quadraticSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
        C * P.E * P.r ^ (-3:ℤ)) ∧
      (∀ i, P.RowBound C fun x => quadraticRow x.G.phase x.q x.θ x.θ' i) ∧
      (∀ l, P.RowBound C fun x => x.line l) ∧
      (∀ i c, P.RowBound C fun x => rowCell x c i) ∧
      (∀ l c, P.RowBound C fun x => x.cell l c) ∧
      ∀ t ∈ L, P.RowBound C (t.eval normals Entry.value) := by
  choose C₁ h₁ b₁ using rowCell_bound κ Kg
  choose C₂ h₂ b₂ using cell_bound κ Kg
  obtain ⟨C₃,h₃,b₃⟩ := monomial_bound κ Kg L hL
  have s₁ : 0 ≤ ∑ i, ∑ c, C₁ i c :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => h₁ i c
  have s₂ : 0 ≤ ∑ l, ∑ c, C₂ l c :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ => h₂ l c
  have r₁ (i : Fin 9) : ∑ c, C₁ i c ≤ ∑ i, ∑ c, C₁ i c :=
    Finset.single_le_sum (f := fun i => ∑ c, C₁ i c)
      (fun i _ => Finset.sum_nonneg fun c _ => h₁ i c) (Finset.mem_univ i)
  have r₂ (l : Line) : ∑ c, C₂ l c ≤ ∑ l, ∑ c, C₂ l c :=
    Finset.single_le_sum (f := fun l => ∑ c, C₂ l c)
      (fun l _ => Finset.sum_nonneg fun c _ => h₂ l c) (Finset.mem_univ l)
  have q₁ (i : Fin 9) (c : Column) : C₁ i c ≤ ∑ c, C₁ i c :=
    Finset.single_le_sum (fun c _ => h₁ i c) (Finset.mem_univ c)
  have q₂ (l : Line) (c : Column) : C₂ l c ≤ ∑ c, C₂ l c :=
    Finset.single_le_sum (fun c _ => h₂ l c) (Finset.mem_univ c)
  refine ⟨(∑ i, ∑ c, C₁ i c) + (∑ l, ∑ c, C₂ l c) + C₃,by positivity,fun {S G} P => ?_⟩
  have hr (i : Fin 9) : P.RowBound ((∑ i, ∑ c, C₁ i c) + (∑ l, ∑ c, C₂ l c) + C₃)
      fun x => quadraticRow x.G.phase x.q x.θ x.θ' i := by
    rw [funext fun x : PairPoint => row_cells x i]
    exact (GeometryPair.RowBound.sum Finset.univ fun c _ => b₁ i c P).mono
      (by linarith [r₁ i])
  refine ⟨fun i => (hr i).quadratic,hr,fun l => ?_,fun i c => (b₁ i c P).mono ?_,
    fun l c => (b₂ l c P).mono ?_,fun t ht => (b₃ P t ht).mono ?_⟩
  · rw [funext fun x : PairPoint => x.line_cells l]
    exact (GeometryPair.RowBound.sum Finset.univ fun c _ => b₂ l c P).mono (by linarith [r₂ l])
  · linarith [r₁ i,q₁ i c]
  · linarith [r₂ l,q₂ l c]
  · linarith

end Curvature.Aggregation.CapInputs
