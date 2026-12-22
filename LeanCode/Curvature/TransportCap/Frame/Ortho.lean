import Curvature.Optical.AngularGeometry.Slab
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Orthonormal triples depending measurably on the form

For the local frames in Definition `st:fm139-1:cap-data`. The Gram--Schmidt process for a fixed
basis of a three-dimensional space is written out in terms of the form. Every step is a Borel
function of the form, and for a positive symmetric form the result is an orthonormal basis.
-/

open Module MeasureTheory
noncomputable section

namespace Curvature.TransportCap.Ortho

open Chart (Form)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Basis (Fin 3) ℝ E) (B : Form E)

/-- Normalization for the form B. -/
def unit (u : E) : E := (√(B u u))⁻¹ • u

def first : E := unit B (b 0)

/-- The second vector before the normalization. -/
def second₀ : E := b 1 - B (b 1) (first b B) • first b B

def second : E := unit B (second₀ b B)

/-- The third vector before the normalization. -/
def third₀ : E := b 2 - B (b 2) (first b B) • first b B - B (b 2) (second b B) • second b B

def third : E := unit B (third₀ b B)

/-- The orthonormalized basis. -/
def triple : Fin 3 → E := ![first b B,second b B,third b B]

section Algebra

variable {B} (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v)

theorem unit_left (u v : E) : B (unit B u) v = (√(B u u))⁻¹ * B u v := by
  rw [unit,map_smul,smul_apply,smul_eq_mul]

theorem unit_right (u v : E) : B v (unit B u) = (√(B u u))⁻¹ * B v u := by
  rw [unit,map_smul,smul_eq_mul]

include hp in
theorem unit_self {u : E} (hu : u ≠ 0) : B (unit B u) (unit B u) = 1 := by
  have h := hp u hu
  rw [unit_left,unit_right]
  have hq := Real.mul_self_sqrt h.le
  have hq' := (Real.sqrt_pos.mpr h).ne'
  field_simp
  rw [sq,hq]

theorem coord_first (i : Fin 3) (hi : i ≠ 0) : b.repr (first b B) i = 0 := by
  rw [first,unit,map_smul,Finsupp.smul_apply,b.repr_self,Finsupp.single_eq_of_ne hi,smul_zero]

theorem coord_second₀ : b.repr (second₀ b B) 1 = 1 ∧ b.repr (second₀ b B) 2 = 0 := by
  rw [second₀,map_sub,map_smul,Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,
    Finsupp.smul_apply,coord_first b 1 (by decide),coord_first b 2 (by decide),b.repr_self]
  simp

theorem coord_second : b.repr (second b B) 2 = 0 := by
  rw [second,unit,map_smul,Finsupp.smul_apply,(coord_second₀ b).2,smul_zero]

theorem coord_third₀ : b.repr (third₀ b B) 2 = 1 := by
  rw [third₀,map_sub,map_sub,map_smul,map_smul,Finsupp.sub_apply,Finsupp.sub_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,coord_first b 2 (by decide),coord_second b,b.repr_self]
  simp

theorem second_ne : second₀ b B ≠ 0 := fun h => by
  have := (coord_second₀ (B := B) b).1
  rw [h,map_zero] at this
  exact zero_ne_one this

theorem third_ne : third₀ b B ≠ 0 := fun h => by
  have := coord_third₀ (B := B) b
  rw [h,map_zero] at this
  exact zero_ne_one this

include hs hp

theorem first_second : B (first b B) (second b B) = 0 := by
  have h1 : B (first b B) (first b B) = 1 := unit_self hp (b.ne_zero 0)
  have h2 : B (first b B) (second₀ b B) = 0 := by
    rw [second₀,map_sub,map_smul,smul_eq_mul,h1,hs (b 1),mul_one,sub_self]
  rw [second,unit_right,h2,mul_zero]

theorem first_third : B (first b B) (third b B) = 0 := by
  have h1 : B (first b B) (first b B) = 1 := unit_self hp (b.ne_zero 0)
  have h2 : B (first b B) (third₀ b B) = 0 := by
    rw [third₀,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h1,
      first_second b hs hp,hs (b 2)]
    ring
  rw [third,unit_right,h2,mul_zero]

theorem second_third : B (second b B) (third b B) = 0 := by
  have h1 : B (second b B) (second b B) = 1 := unit_self hp (second_ne (B := B) b)
  have h2 : B (second b B) (third₀ b B) = 0 := by
    rw [third₀,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h1,
      hs (second b B) (first b B),first_second b hs hp,hs (b 2) (second b B)]
    ring
  rw [third,unit_right,h2,mul_zero]

/-- For a positive symmetric form the triple is orthonormal. -/
theorem triple_ortho (i j : Fin 3) : B (triple b B i) (triple b B j) = if i = j then 1 else 0 := by
  have h00 : B (first b B) (first b B) = 1 := unit_self hp (b.ne_zero 0)
  have h11 : B (second b B) (second b B) = 1 := unit_self hp (second_ne (B := B) b)
  have h22 : B (third b B) (third b B) = 1 := unit_self hp (third_ne (B := B) b)
  have h01 := first_second b hs hp
  have h02 := first_third b hs hp
  have h12 := second_third b hs hp
  fin_cases i <;> fin_cases j <;>
    simp [triple,h00,h11,h22,h01,h02,h12,hs (second b B) (first b B),
      hs (third b B) (first b B),hs (third b B) (second b B)]

/-- For a positive symmetric form the triple is a basis. -/
theorem exists_basis : ∃ c : Basis (Fin 3) ℝ E, ∀ i, c i = triple b B i := by
  have hli : LinearIndependent ℝ (triple b B) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hz : B (∑ j, a j • triple b B j) (triple b B i) = a i := by
      rw [map_sum,sum_apply]
      simp only [map_smul,smul_apply,triple_ortho b hs hp,smul_eq_mul,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [ha,map_zero] at hz
    exact hz.symm
  have hd : Fintype.card (Fin 3) = finrank ℝ E := (finrank_eq_card_basis b).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hd,fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

end Algebra

section Borel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem evaluate_borel {f g : Form E → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun B : Form E => B (f B) (g B) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : ProperSpace (Form E) := FiniteDimensional.proper_real _
  have hc : Continuous fun z : Form E × E × E => z.1 z.2.1 z.2.2 :=
    (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  exact hc.measurable.comp (measurable_id.prodMk (hf.prodMk hg))

theorem unit_borel {f : Form E → E} (hf : Measurable f) :
    Measurable fun B : Form E => unit B (f B) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  exact ((evaluate_borel hf hf).sqrt.inv).smul hf

theorem project_borel {f g : Form E → E} (hf : Measurable f) (hg : Measurable g) (u : E) :
    Measurable fun B : Form E => f B - B u (g B) • g B := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  exact hf.sub ((evaluate_borel measurable_const hg).smul hg)

/-- The orthonormalized basis is a Borel function of the form. -/
theorem triple_borel (i : Fin 3) : Measurable fun B : Form E => triple b B i := by
  have h1 : Measurable fun B : Form E => first b B := unit_borel measurable_const
  have h2 : Measurable fun B : Form E => second b B :=
    unit_borel (project_borel measurable_const h1 (b 1))
  have h3 : Measurable fun B : Form E => third b B :=
    unit_borel (project_borel (project_borel measurable_const h1 (b 2)) h2 (b 2))
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

end Borel

end Curvature.TransportCap.Ortho
