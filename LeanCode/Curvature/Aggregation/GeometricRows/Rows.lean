import Curvature.Aggregation.GeometricRows.Fields

/-!
# The rows of the canonical coefficient

For Lemma `st:fd144-1:compact-adjoint`. The expression `λλ'𝕮` of Lemma `st:a17-b2-geometry:rows` is
the sum of the products of the four parts `τ/q`, `-Z/q²`, `2z/q`, `k(N',N')` of `F` with the three
derivatives of the compact scalars, of five rows with a derivative of a coefficient and of nine
quadratic rows. All of them are jointly continuous in the point of the closed slab and in the two
angles on the set where `h > 0`.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (F K RegularOn U V Xi Z acceleration amplitude chi coefficient_rows divU
  divU_eq domain domain_open domain_range phaseOperator q s screenD sigma sinSq sliceD z)
open Optical.NormalData (Event)
open Optical.PhaseSlab (tau)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-! ### The groups -/

section Groups

variable (P : SpherePhase D) (p : Event) (θ θ' : Sphere)

/-- The parts `τ/q`, `-Z/q²`, `J_Ξ = 2z/q` and `K_n = k(N',N')` of `F`. -/
def part : Fin 4 → ℝ := ![tau P p θ / q P p θ θ',-(Z P p θ θ' / q P p θ θ' ^ 2),
  2 * z P p θ θ' / q P p θ θ',K P p θ']

/-- The rows `(Nf)f'`, `-s(Vf)f'/h` and `f(Uf')/h`. -/
def scalarRow (f g : Event → ℝ) : Fin 3 → ℝ :=
  ![diff J f p ((0:ℝ),PhaseSlab.normal P p θ) * g p,
    -(s P p θ θ' * diff J f p ((0:ℝ),V P p θ θ') * g p / sinSq P p θ θ'),
    f p * diff J g p ((0:ℝ),U P p θ θ') / sinSq P p θ θ']

/-- The five rows with a derivative of a coefficient. -/
def slopeRow : Fin 5 → ℝ :=
  ![diff J (fun r => tau P r θ) p ((0:ℝ),PhaseSlab.normal P p θ) / q P p θ θ',
    -(s P p θ θ' * diff J (fun r => tau P r θ) p ((0:ℝ),V P p θ θ') /
      (sinSq P p θ θ' * q P p θ θ')),
    -(sliceD D p (fun r => two (chi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') /
      (sinSq P p θ θ' * q P p θ θ' ^ 2)),
    2 * sliceD D p (fun r => one (Xi P r θ')) (U P p θ θ') (fun _ => U P p θ θ') /
      (sinSq P p θ θ' * q P p θ θ'),
    screenD P p θ' (fun r => K P r θ') (U P p θ θ') / sinSq P p θ θ']

/-- The nine quadratic rows. -/
def quadraticRow : Fin 9 → ℝ :=
  ![-(tau P p θ * sigma P p θ θ' / (sinSq P p θ θ' * q P p θ θ' ^ 2)),
    2 * Z P p θ θ' * sigma P p θ θ' / (sinSq P p θ θ' * q P p θ θ' ^ 3),
    -(2 * chi P p θ' (acceleration P p θ θ') (U P p θ θ') /
      (sinSq P p θ θ' * q P p θ θ' ^ 2)),
    -(2 * z P p θ θ' * sigma P p θ θ' / (sinSq P p θ θ' * q P p θ θ' ^ 2)),
    2 * Xi P p θ' (acceleration P p θ θ') / (sinSq P p θ θ' * q P p θ θ'),
    tau P p θ * divU P p θ θ' / q P p θ θ',
    -(Z P p θ θ' * divU P p θ θ' / q P p θ θ' ^ 2),
    2 * z P p θ θ' * divU P p θ θ' / q P p θ θ',
    K P p θ' * divU P p θ θ']

theorem part_sum : F P p θ θ' = ∑ i, part P p θ θ' i := by
  simp only [F,part,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

variable {p θ θ'}

/-- `λλ'𝕮` is the sum of all rows. -/
theorem rows_sum {f g : Event → ℝ} (h : p ∈ domain P θ θ')
    (hf : RegularOn Space J 1 f (domain P θ θ')) (hg : RegularOn Space J 1 g (domain P θ θ'))
    {l l' : ℝ} (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (l * l' : ℂ) * phaseOperator P θ θ' l (fun r => amplitude P r θ θ' l' f g) p =
      (((∑ i, ∑ j, part P p θ θ' i * scalarRow P p θ θ' f g j) +
        ∑ i, f p * g p * slopeRow P p θ θ' i + ∑ i, f p * g p * quadraticRow P p θ θ' i : ℝ) :
          ℂ) := by
  rw [coefficient_rows P (mem_univ θ) (mem_univ θ') subset_rfl
    (domain_open P (mem_univ θ) (mem_univ θ')) h hf hg hl hl']
  refine congrArg Complex.ofReal ?_
  rw [← Finset.sum_mul_sum,← part_sum,← Finset.mul_sum,← Finset.mul_sum]
  simp only [scalarRow,slopeRow,quadraticRow,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring

end Groups

/-! ### Continuity -/

/-- The set `{h > 0}` of the points of the slab and of the pairs of angles. -/
def pairDomain (P : SpherePhase D) : Set (Event × (Sphere × Sphere)) :=
  {w | w.1 ∈ domain P w.2.1 w.2.2}

/-- A function of the point and of the two angles which is jointly continuous where `h > 0`. -/
def PairContinuous (P : SpherePhase D) (B : Event → Sphere → Sphere → ℝ) : Prop :=
  ContinuousOn (fun w : Event × (Sphere × Sphere) => B w.1 w.2.1 w.2.2) (pairDomain P)

section Continuity

variable (P : SpherePhase D)

theorem pairDomain_subset : pairDomain P ⊆ side J.carrier Space ×ˢ univ :=
  fun _ hw => ⟨⟨hw.1.1,mem_univ _⟩,mem_univ _⟩

variable {P} in
theorem PairField.pair {B : Event → Sphere → Sphere → ℝ} (hB : PairField J B) :
    PairContinuous P B := hB.value.mono (pairDomain_subset P)

theorem inverse_q : PairContinuous P fun p θ θ' => (q P p θ θ')⁻¹ :=
  (field_q P).pair.inv₀ fun _ hw => (domain_range P hw.2).2.2

theorem inverse_sinSq : PairContinuous P fun p θ θ' => (sinSq P p θ θ')⁻¹ :=
  (field_sinSq P).pair.inv₀ fun _ hw => hw.2.ne'

private theorem spatial {A : Set (Event × (Sphere × Sphere))}
    {X : Event × (Sphere × Sphere) → Space} (hX : ContinuousOn X A) :
    ContinuousOn (fun w => ((0:ℝ),X w)) A := continuousOn_const.prodMk hX

private theorem quotient_power (x h q : ℝ) (n : ℕ) : x / (h * q ^ n) = x * (h⁻¹ * q⁻¹ ^ n) := by
  rw [div_eq_mul_inv,mul_inv,inv_pow]

private theorem quotient_single (x h q : ℝ) : x / (h * q) = x * (h⁻¹ * q⁻¹) := by
  rw [div_eq_mul_inv,mul_inv]

private theorem power_inverse (x q : ℝ) (n : ℕ) : x / q ^ n = x * q⁻¹ ^ n := by
  rw [div_eq_mul_inv,inv_pow]

theorem part_continuous (i : Fin 4) : PairContinuous P fun p θ θ' => part P p θ θ' i := by
  have hq := inverse_q P
  have ht := (field_tau P).pair (P := P)
  have hZ := (field_Z P).pair (P := P)
  have hz := (field_z P).pair (P := P)
  fin_cases i
  · exact (ht.mul hq).congr fun _ _ => div_eq_mul_inv _ _
  · exact (hZ.mul (hq.pow 2)).neg.congr fun _ _ => congrArg Neg.neg (power_inverse _ _ 2)
  · exact ((continuousOn_const (c := (2:ℝ))).mul hz |>.mul hq).congr fun _ _ => div_eq_mul_inv _ _
  · exact (field_K' P).pair

section Scalars

variable {f g : Event → Sphere → ℝ} (hf : P.JointFunction f) (hg : P.JointFunction g)
include hf hg

theorem scalarRow_continuous (i : Fin 3) : PairContinuous P fun p θ θ' =>
    scalarRow P p θ θ' (fun r => f r θ) (fun r => g r θ') i := by
  have hs := pairDomain_subset P
  have hh := inverse_sinSq P
  have f₁ := PairField.left hf
  have g₁ := PairField.right hg
  have n := (field_N P).value.mono hs
  have u := (field_U P).value.mono hs
  have v := (field_V P).value.mono hs
  fin_cases i
  · exact (f₁.along hs (spatial n)).mul g₁.pair
  · exact ((((field_s P).pair (P := P)).mul (f₁.along hs (spatial v))).mul
      g₁.pair |>.mul hh).neg.congr fun _ _ => congrArg Neg.neg (div_eq_mul_inv _ _)
  · exact ((f₁.pair (P := P)).mul (g₁.along hs (spatial u)) |>.mul hh).congr
      fun _ _ => div_eq_mul_inv _ _

end Scalars

/-- The covariant derivatives of `χ'` and `Ξ'` on `U`. -/
theorem covariant_continuous :
    (PairContinuous P fun p θ θ' =>
      sliceD D p (fun r => two (chi P r θ')) (U P p θ θ') (fun _ => U P p θ θ')) ∧
    (PairContinuous P fun p θ θ' =>
      sliceD D p (fun r => one (Xi P r θ')) (U P p θ θ') (fun _ => U P p θ θ')) ∧
    (PairContinuous P fun p θ θ' => chi P p θ' (acceleration P p θ θ') (U P p θ θ')) ∧
    PairContinuous P fun p θ θ' => Xi P p θ' (acceleration P p θ θ') := by
  have hs := pairDomain_subset P
  have u := (field_U P).value.mono hs
  have a := acceleration_continuous P hs
  have h₁ : PairContinuous P fun p θ θ' => chi P p θ' (acceleration P p θ θ') (U P p θ θ') :=
    (((field_chi' P).value.mono hs).clm_apply a).clm_apply u
  have h₂ : PairContinuous P fun p θ θ' => Xi P p θ' (acceleration P p θ θ') :=
    ((field_Xi' P).value.mono hs).clm_apply a
  refine ⟨?_,?_,h₁,h₂⟩
  · refine (((field_Z P).along hs (spatial u)).sub
      ((continuousOn_const (c := (2:ℝ))).mul h₁)).congr fun w hw => ?_
    exact eq_sub_of_add_eq (Canonical.Z_derivative P hw.1.1 (mem_univ w.2.1) (mem_univ w.2.2)).symm
  · refine (((field_z P).along hs (spatial u)).sub h₂).congr fun w hw => ?_
    exact eq_sub_of_add_eq (Canonical.z_derivative P hw.1.1 (mem_univ w.2.1) (mem_univ w.2.2)).symm

/-- `D_U = Div₄(U/h)`. -/
theorem divU_continuous : PairContinuous P (divU P) := by
  have hs := pairDomain_subset P
  have hh := inverse_sinSq P
  have u := (field_U P).value.mono hs
  refine ((((divergence_continuous P hs).add (slope_continuous (D := D) hs u)).mul hh).add
    (((continuousOn_const (c := (2:ℝ))).mul (field_s P).pair |>.mul (sigma_continuous P hs)).mul
      (hh.pow 2))).congr fun w hw => ?_
  refine (divU_eq P (mem_univ w.2.1) (mem_univ w.2.2) subset_rfl
    (domain_open P (mem_univ _) (mem_univ _)) hw).trans ?_
  exact congrArg₂ (fun x y : ℝ => x + y) (div_eq_mul_inv _ _) (power_inverse _ _ 2)

theorem slopeRow_continuous (i : Fin 5) : PairContinuous P fun p θ θ' => slopeRow P p θ θ' i := by
  have hs := pairDomain_subset P
  have hh := inverse_sinSq P
  have hq := inverse_q P
  have n := (field_N P).value.mono hs
  have u := (field_U P).value.mono hs
  have v := (field_V P).value.mono hs
  obtain ⟨c₁,c₂,-,-⟩ := covariant_continuous P
  fin_cases i
  · exact (((field_tau P).along hs (spatial n)).mul hq).congr
      fun _ _ => div_eq_mul_inv _ _
  · exact ((((field_s P).pair (P := P)).mul ((field_tau P).along hs (spatial v))).mul
      (hh.mul hq)).neg.congr fun _ _ => congrArg Neg.neg (quotient_single _ _ _)
  · exact (c₁.mul (hh.mul (hq.pow 2))).neg.congr fun _ _ =>
      congrArg Neg.neg (quotient_power _ _ _ 2)
  · exact (((continuousOn_const (c := (2:ℝ))).mul c₂).mul (hh.mul hq)).congr fun _ _ =>
      quotient_single _ _ _
  · exact (((field_K' P).along hs (spatial u)).mul hh).congr fun w hw => by
      refine (div_eq_mul_inv _ _).trans (congrArg (· * _) ?_)
      exact (Canonical.K_derivative P hw.1.1 (mem_univ w.2.1) (mem_univ w.2.2)).symm

theorem quadraticRow_continuous (i : Fin 9) :
    PairContinuous P fun p θ θ' => quadraticRow P p θ θ' i := by
  have hs := pairDomain_subset P
  have hh := inverse_sinSq P
  have hq := inverse_q P
  have ht := (field_tau P).pair (P := P)
  have hZ := (field_Z P).pair (P := P)
  have hz := (field_z P).pair (P := P)
  have hK := (field_K' P).pair (P := P)
  have hσ := sigma_continuous P hs
  have hd := divU_continuous P
  have h₂ : ContinuousOn (fun _ : Event × (Sphere × Sphere) => (2:ℝ)) (pairDomain P) :=
    continuousOn_const
  obtain ⟨-,-,c₁,c₂⟩ := covariant_continuous P
  fin_cases i
  · exact ((ht.mul hσ).mul (hh.mul (hq.pow 2))).neg.congr fun _ _ =>
      congrArg Neg.neg (quotient_power _ _ _ 2)
  · exact (((h₂.mul hZ).mul hσ).mul (hh.mul (hq.pow 3))).congr fun _ _ => quotient_power _ _ _ 3
  · exact ((h₂.mul c₁).mul (hh.mul (hq.pow 2))).neg.congr fun _ _ =>
      congrArg Neg.neg (quotient_power _ _ _ 2)
  · exact (((h₂.mul hz).mul hσ).mul (hh.mul (hq.pow 2))).neg.congr fun _ _ =>
      congrArg Neg.neg (quotient_power _ _ _ 2)
  · exact ((h₂.mul c₂).mul (hh.mul hq)).congr fun _ _ => quotient_single _ _ _
  · exact ((ht.mul hd).mul hq).congr fun _ _ => div_eq_mul_inv _ _
  · exact ((hZ.mul hd).mul (hq.pow 2)).neg.congr fun _ _ =>
      congrArg Neg.neg (power_inverse _ _ 2)
  · exact (((h₂.mul hz).mul hd).mul hq).congr fun _ _ => div_eq_mul_inv _ _
  · exact hK.mul hd

end Continuity

end Curvature.Aggregation.GeometricRows
