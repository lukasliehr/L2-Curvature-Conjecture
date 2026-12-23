import Curvature.Aggregation.GeometricRows.Columns

/-!
# The parts of σ, A_U and D_U and the prefactors

For Lemma `st:fd144-1:geometry-degrees`. The formulas of Lemmas `st:PIV-B2:Us-lemma` and
`st:PIV-B2:acceleration-lemma` are split into the five columns `S`, `P_k`, `Θ,Θ'`, `α,α'`, `𝔞`. With
the number `2,1,0,1,1` of a column the degrees of `σ`, `A_U` and `D_U` are this number minus 4,
minus 3 and minus 0. The prefactors `H = τ/q-Z/q²`, `J_Ξ = 2z/q`, `K = k(N',N')` have the degrees
2, 1, 0.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open Angular.Assembled (PairVector)
open CapInputs
open Chart (Form)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (K Theta Twist U V Xi Z acceleration acceleration_eq alpha chi diffN divU
  divU_eq divergence_U domain_open endo endo_pair formTrace logGrad q s sigma sigma_eq sinSq z zeta)
open Optical.PhaseSlab (tau)

/-! ### Columns -/

/-- The columns `S`, `P_k`, `Θ,Θ'`, `α,α'` and `𝔞`. -/
inductive Column
  | shear | second | theta | alpha | lapse
  deriving DecidableEq, Fintype

namespace Column

/-- The entries of a column. -/
def entries : Column → Set Entry
  | shear => fieldClass 0 .chi ∪ fieldClass 1 .chi
  | second => outsideClass .k
  | theta => (fieldClass 0 .chi ∪ fieldClass 1 .chi) ∪ outsideClass .k
  | alpha => fieldClass 0 .alpha ∪ fieldClass 1 .alpha
  | lapse => outsideClass .acc

/-- The inverse degree of `D_U` in a column. -/
def degree : Column → ℤ
  | shear => 2
  | second => 1
  | theta => 0
  | alpha => 1
  | lapse => 1

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Column → M) :
    ∑ c, f c = f shear + f second + f theta + f alpha + f lapse := by
  have h : (Finset.univ : Finset Column) = {shear,second,theta,alpha,lapse} := rfl
  rw [h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [add_assoc]

end Column

namespace PairPoint

variable (x : PairPoint)

/-- The parts of `σ`. -/
def sigmaPart : Column → ℝ
  | .shear => -x.S₀ x.Uv x.Uv
  | .second => -x.Pk x.Uv x.Uv
  | .theta => x.sv * (x.qv * x.thetav 0 x.Vv x.Vv)
  | .alpha => x.hv * x.G.slab.slice x.q (x.alphav 0) x.Vv
  | .lapse => 0

/-- The parts of `A_U`. -/
def accPart : Column → Space
  | .shear => x.proj 1 (endo x.G.slab x.q x.S₀ x.Uv)
  | .second => x.proj 1 (endo x.G.slab x.q x.Pk x.Uv)
  | .theta => -(x.qv • endo x.G.slab x.q (x.thetav 1) x.Uv)
  | .alpha => x.hv • x.proj 1 (x.alphav 0)
  | .lapse => 0

/-- The parts of `div_ΣU+𝔞·U`. -/
def divergencePart : Column → ℝ
  | .shear => formTrace x.G.slab x.q x.S₀
  | .second => formTrace x.G.slab x.q x.Pk
  | .theta => -(x.qv * formTrace x.G.slab x.q (x.thetav 1)) - x.thetav 0 x.Vv x.Vv
  | .alpha => -(x.sv * x.G.slab.slice x.q (x.alphav 0) x.Vv) -
      x.G.slab.slice x.q (x.alphav 1) x.Uv
  | .lapse => x.G.slab.slice x.q (logGrad x.G.slab x.q) x.Uv

/-- The parts of `D_U`. -/
def divPart (c : Column) : ℝ :=
  x.hv⁻¹ * x.divergencePart c + 2 * (x.sv * (x.hv⁻¹ * (x.hv⁻¹ * x.sigmaPart c)))

theorem sigma_sum : sigma x.G.phase x.q x.θ x.θ' = ∑ c, x.sigmaPart c := by
  rw [Column.sum_eq,(sigma_eq x.G.phase x.mem (mem_univ x.θ) (mem_univ x.θ')).2,x.twist_eq]
  change -((x.S₀ + x.Pk) x.Uv x.Uv) + x.sv * x.qv * x.thetav 0 x.Vv x.Vv +
    x.hv * x.G.slab.slice x.q (x.alphav 0) x.Vv = _
  simp only [sigmaPart,add_apply]
  ring

theorem acceleration_sum : acceleration x.G.phase x.q x.θ x.θ' = ∑ c, x.accPart c := by
  rw [Column.sum_eq,(acceleration_eq x.G.phase x.mem (mem_univ x.θ) (mem_univ x.θ')).2,x.twist_eq]
  have h : endo x.G.slab x.q (x.S₀ + x.Pk) x.Uv =
      endo x.G.slab x.q x.S₀ x.Uv + endo x.G.slab x.q x.Pk x.Uv := by
    simp only [endo,ContinuousLinearMap.comp_add,add_apply]
  change x.hv • x.proj 1 (x.alphav 0) + x.proj 1 (endo x.G.slab x.q (x.S₀ + x.Pk) x.Uv) -
    x.qv • endo x.G.slab x.q (x.thetav 1) x.Uv = _
  rw [h,map_add]
  simp only [accPart]
  abel

theorem trace_sub (A B : Form Space) : formTrace x.G.slab x.q (A - B) =
    formTrace x.G.slab x.q A - formTrace x.G.slab x.q B := by
  simp only [trace_sum,sub_apply,Finset.sum_sub_distrib]

theorem trace_add (A B : Form Space) : formTrace x.G.slab x.q (A + B) =
    formTrace x.G.slab x.q A + formTrace x.G.slab x.q B := by
  simp only [trace_sum,add_apply,Finset.sum_add_distrib]

theorem divU_sum : divU x.G.phase x.q x.θ x.θ' = ∑ c, x.divPart c := by
  have h : x.q ∈ Canonical.domain x.G.phase x.θ x.θ' := ⟨⟨x.mem,mem_univ _⟩,x.separated⟩
  have h₀ : x.hv ≠ 0 := x.separated.ne'
  have ht : formTrace x.G.slab x.q (x.thetav 0) - x.sv * formTrace x.G.slab x.q (x.thetav 1) =
      formTrace x.G.slab x.q x.S₀ + formTrace x.G.slab x.q x.Pk -
        x.qv * formTrace x.G.slab x.q (x.thetav 1) := by
    have h₁ : x.thetav 0 - x.thetav 1 = x.S₀ + x.Pk := x.twist_eq
    have h₂ := (x.trace_sub (x.thetav 0) (x.thetav 1)).symm.trans
      ((congrArg (formTrace x.G.slab x.q) h₁).trans (x.trace_add _ _))
    have h₃ : x.qv = x.sv - 1 := rfl
    rw [h₃]
    linear_combination h₂
  rw [divU_eq x.G.phase (mem_univ x.θ) (mem_univ x.θ') subset_rfl
    (domain_open x.G.phase (mem_univ x.θ) (mem_univ x.θ')) h,
    divergence_U x.G.phase x.mem (mem_univ x.θ) (mem_univ x.θ'),x.sigma_sum]
  change (formTrace x.G.slab x.q (x.thetav 0) - x.sv * formTrace x.G.slab x.q (x.thetav 1) -
    x.sv * x.G.slab.slice x.q (x.alphav 0) x.Vv - x.thetav 0 x.Vv x.Vv -
      x.G.slab.slice x.q (x.alphav 1) x.Uv +
        x.G.slab.slice x.q (logGrad x.G.slab x.q) x.Uv) / x.hv +
          2 * x.sv * (∑ c, x.sigmaPart c) / x.hv ^ 2 = _
  rw [ht]
  simp only [divPart,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Column.sum_eq x.divergencePart]
  simp only [divergencePart]
  field_simp
  ring

end PairPoint

/-! ### Degrees of the parts -/

section Widen

variable {A B : Set Entry} {d : ℤ}

theorem Expands.widen {f : PairPoint → ℝ} (h : Ex [A] d f) (hA : A ⊆ B) : Ex [B] d f :=
  Expands.mono h (.cons hA .nil) le_rfl

theorem FormEx.widen {F : PairPoint → Form Space} (h : FormEx [A] d F) (hA : A ⊆ B) :
    FormEx [B] d F := fun i j => Expands.widen (h i j) hA

theorem VecEx.widen {X : PairPoint → Space} (h : VecEx [A] d X) (hA : A ⊆ B) : VecEx [B] d X :=
  fun i => Expands.widen (h i) hA

theorem VecEx.zero (c : List (Set Entry)) : VecEx c d fun _ => 0 := fun i =>
  Expands.zero.congr fun x => by simp only [PairPoint.coord,map_zero,Pi.zero_apply]

/-- The components of `BX` for a bilinear form `B`. -/
theorem FormEx.endo {F : PairPoint → Form Space} {X : PairPoint → Space} {d' : ℤ}
    (hF : FormEx [A] d F) (hX : VecEx [] d' X) :
    VecEx [A] (d + d') fun x => Canonical.endo x.G.slab x.q (F x) (X x) := fun i =>
  ((hF.value hX (vec_frame i)).le (by rw [zero_add])).congr fun x =>
    (x.coord_eq _ i).symm.trans (endo_pair (D := x.G.slab) x.mem (F x) (X x) (x.frame i))

end Widen

theorem form_S : FormEx [Column.shear.entries] 0 PairPoint.S₀ :=
  ((form_chi 0).widen subset_union_left).sub ((form_chi 1).widen subset_union_right)

theorem form_theta (m : Fin 2) : FormEx [Column.theta.entries] 0 fun x => x.thetav m := by
  have h : fieldClass m .chi ⊆ Column.theta.entries := by
    fin_cases m
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
  exact fun i j => (((form_chi m).widen h i j).add
    ((form_kv m).widen subset_union_right i j)).congr fun x => by
      change x.thetav m _ _ = _
      rw [x.theta_eq m]
      rfl

theorem vec_alphas (m : Fin 2) : VecEx [Column.alpha.entries] 0 fun x => x.alphav m := by
  refine (vec_alpha m).widen ?_
  fin_cases m
  · exact subset_union_left
  · exact subset_union_right

/-- The parts of `σ`. -/
theorem sigma_degree (c : Column) : Ex [c.entries] (c.degree - 4) fun x => x.sigmaPart c := by
  cases c
  · exact (form_S.value vec_U vec_U).neg.le (by norm_num [Column.degree])
  · exact (form_Pk.value vec_U vec_U).neg.le (by norm_num [Column.degree])
  · exact (ex_s.mul (ex_q.mul ((form_theta 0).value vec_V vec_V))).le (by norm_num [Column.degree])
  · exact (ex_h.mul ((vec_alphas 0).product vec_V)).le (by norm_num [Column.degree])
  · exact Expands.zero

/-- The parts of `A_U`. -/
theorem acceleration_degree (c : Column) :
    VecEx [c.entries] (c.degree - 3) fun x => x.accPart c := by
  cases c
  · exact ((form_S.endo vec_U).proj 1).le (by norm_num [Column.degree])
  · exact ((form_Pk.endo vec_U).proj 1).le (by norm_num [Column.degree])
  · exact ((VecEx.smul ex_q ((form_theta 1).endo vec_U)).neg).le (by norm_num [Column.degree])
  · exact (VecEx.smul ex_h ((vec_alphas 0).proj 1)).le (by norm_num [Column.degree])
  · exact VecEx.zero _

/-- The parts of `div_ΣU+𝔞·U`. -/
theorem divergence_degree (c : Column) :
    Ex [c.entries] (c.degree - 2) fun x => x.divergencePart c := by
  cases c
  · exact form_S.trace.le (by norm_num [Column.degree])
  · exact form_Pk.trace.le (by norm_num [Column.degree])
  · exact ((ex_q.mul (form_theta 1).trace).neg.le (by norm_num [Column.degree])).sub
      (((form_theta 0).value vec_V vec_V).le (by norm_num [Column.degree]))
  · exact ((ex_s.mul ((vec_alphas 0).product vec_V)).neg.le (by norm_num [Column.degree])).sub
      (((vec_alphas 1).product vec_U).le (by norm_num [Column.degree]))
  · exact (vec_acc.product vec_U).le (by norm_num [Column.degree])

/-- The parts of `D_U`. -/
theorem divU_degree (c : Column) : Ex [c.entries] c.degree fun x => x.divPart c := by
  refine ((ex_h_inv.mul (divergence_degree c)).le ?_).add
    (((ex_s.mul (ex_h_inv.mul (ex_h_inv.mul (sigma_degree c)))).smul 2).le ?_)
  · linarith
  · linarith

/-! ### Prefactors -/

/-- The entries of `τ` and `χ'`. -/
def shearEntries : Set Entry := fieldClass 0 .tau ∪ fieldClass 1 .chi

/-- The entries of `ζ'` and `α'`. -/
def torsionEntries : Set Entry := fieldClass 1 .zeta ∪ fieldClass 1 .alpha

theorem ex_Z : Ex [fieldClass 1 .chi] (-2) fun x => Z x.G.phase x.q x.θ x.θ' :=
  (form_chi 1).value vec_U vec_U

theorem ex_K : Ex [outsideClass .k] 0 fun x => K x.G.phase x.q x.θ' :=
  form_k.value (vec_N 1) (vec_N 1)

/-- `Ξ'`. -/
theorem lin_Xi : LinEx [torsionEntries] 0 fun x => Xi x.G.phase x.q x.θ' := fun i =>
  (((lin_zeta 1 i).widen subset_union_left).add
    ((((vec_alpha 1).product ((vec_frame i).proj 1)).smul (1/2)).widen subset_union_right)).congr
      fun _ => rfl

theorem ex_z : Ex [torsionEntries] (-1) fun x => z x.G.phase x.q x.θ x.θ' :=
  (lin_Xi.value vec_U).le (by norm_num)

/-- `τ/q` has degree 2. -/
theorem line_tau : Ex [fieldClass 0 .tau] 2 fun x =>
    tau x.G.phase x.q x.θ / q x.G.phase x.q x.θ x.θ' :=
  ((ex_q_inv.mul ex_tau).le (by norm_num)).congr fun _ => div_eq_inv_mul _ _

/-- `Z/q²` has degree 2. -/
theorem line_Z : Ex [fieldClass 1 .chi] 2 fun x =>
    Z x.G.phase x.q x.θ x.θ' / q x.G.phase x.q x.θ x.θ' ^ 2 :=
  ((ex_q_inv.mul (ex_q_inv.mul ex_Z)).le (by norm_num)).congr fun x => by
    rw [div_eq_inv_mul,sq,mul_inv,mul_assoc]
    rfl

/-- `2z/q` has degree 1. -/
theorem line_z : Ex [torsionEntries] 1 fun x =>
    2 * z x.G.phase x.q x.θ x.θ' / q x.G.phase x.q x.θ x.θ' :=
  ((ex_q_inv.mul (ex_z.smul 2)).le (by norm_num)).congr fun _ => div_eq_inv_mul _ _

/-- `H = τ/q-Z/q²` has degree 2. -/
theorem line_H : Ex [shearEntries] 2 fun x => Canonical.coefH x.G.phase x.q x.θ x.θ' :=
  (line_tau.widen subset_union_left).sub (line_Z.widen subset_union_right)

end Curvature.Aggregation.GeometricRows
