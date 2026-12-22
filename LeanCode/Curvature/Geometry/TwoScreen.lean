import Curvature.Geometry.Optical

/-!
# Trace-free algebra in two dimensions

Lemma `st:fd010-2:two-screen`. All components refer to one
orthonormal basis. The formula for the square is an equality
of bilinear forms on the entire space.
-/

open Module
noncomputable section

namespace Curvature.Optical.TwoScreen

abbrev Array₂ := Fin 2 → Fin 2 → ℝ

def tr (B : Array₂) : ℝ := ∑ i, B i i

def sq (B : Array₂) : Array₂ := fun i j => ∑ k, B i k * B k j

def tf (B : Array₂) : Array₂ := fun i j => B i j - (2:ℝ)⁻¹ * tr B * if i = j then 1 else 0

def lengthSq (B : Array₂) : ℝ := ∑ i, ∑ j, B i j ^ 2

theorem norm_identity (B : Array₂) :
    lengthSq B = 1/2 * (tr B)^2 + lengthSq (tf B) := by
  simp [lengthSq,tf,tr,Fin.sum_univ_two]
  ring

theorem square_identity (B : Array₂) (i j : Fin 2) :
    tf (sq B) i j = tr B * tf B i j := by
  fin_cases i <;> fin_cases j <;> simp [tf,sq,tr,Fin.sum_univ_two] <;> ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def entries (b : Basis (Fin 2) ℝ V) (F : LinearMap.BilinForm ℝ V) : Array₂ :=
  fun i j => F (b i) (b j)

def traceFree (g : LinearMap.BilinForm ℝ V) (b : Basis (Fin 2) ℝ V)
    (F : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  F - ((2:ℝ)⁻¹ * tr (entries b F)) • g

def square (b : Basis (Fin 2) ℝ V) (F : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ V :=
  ∑ i, (F.flip (b i)).smulRight (F (b i))

theorem square_apply (b : Basis (Fin 2) ℝ V) (F : LinearMap.BilinForm ℝ V) (x y : V) :
    square b F x y = ∑ i, F x (b i) * F (b i) y := by
  simp only [square,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem entries_tf {g : LinearMap.BilinForm ℝ V} {b : Basis (Fin 2) ℝ V}
    (hb : Observer.OrthoFrame g b) (F : LinearMap.BilinForm ℝ V) :
    entries b (traceFree g b F) = tf (entries b F) := by
  funext i j
  simp only [entries,traceFree,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hb i j,tf]

theorem identities {g : LinearMap.BilinForm ℝ V} {b : Basis (Fin 2) ℝ V}
    (hb : Observer.OrthoFrame g b) (F : LinearMap.BilinForm ℝ V) :
    lengthSq (entries b F) = 1/2 * (tr (entries b F))^2 +
      lengthSq (entries b (traceFree g b F)) ∧
    traceFree g b (square b F) = tr (entries b F) • traceFree g b F := by
  refine ⟨by rw [entries_tf hb,norm_identity],?_⟩
  have he : entries b (square b F) = sq (entries b F) :=
    funext fun _ => funext fun _ => square_apply _ _ _ _
  apply b.ext
  intro i
  apply b.ext
  intro j
  change entries b (traceFree g b (square b F)) i j =
    tr (entries b F) * entries b (traceFree g b F) i j
  rw [entries_tf hb,he,entries_tf hb,square_identity]

end Curvature.Optical.TwoScreen
