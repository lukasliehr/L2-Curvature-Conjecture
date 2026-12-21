import Curvature.Sobolev.Complexification

/-!
# Complexification of a real orthonormal identification

For `st:heat-a:plane`, use the complexification and the first-linear
pairing of Section 4 in each fibre. The real and imaginary projections
go back to the original real fibre, so no regularity of its arbitrarily
chosen standard basis is needed.
-/

open scoped ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.Fibre
open Sobolev Complexified

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

def imag (z : Complexified V) : V := realPart V (-Complex.I • z)

@[simp] theorem imag_ofPair (u v : V) : imag (ofPair u v) = v := by
  rw [imag,neg_smul,I_smul_ofPair,map_neg,realPart_ofPair,neg_neg]

@[simp] theorem assemble (z : Complexified V) : ofPair (realPart V z) (imag z) = z :=
  ofPair_decomposition z

theorem decompose (z : Complexified V) : ∃ u v, z = ofPair u v := ⟨_,_,(assemble z).symm⟩

@[simp] theorem zero_pair : ofPair (0 : V) 0 = 0 := by simp [ofPair]

theorem add_pair (u v w y : V) :
    ofPair u v + ofPair w y = ofPair (u + w) (v + y) := by
  simp only [ofPair,map_add,smul_add]
  abel

theorem smul_pair (c : ℂ) (u v : V) :
    c • ofPair u v = ofPair (c.re • u - c.im • v) (c.re • v + c.im • u) := by
  apply PiLp.ext
  intro i
  apply Complex.ext <;> simp [ofPair,Complex.real_smul] <;> ring

@[simp] theorem imag_add (z w : Complexified V) : imag (z + w) = imag z + imag w := by
  simp [imag,smul_add]

@[simp] theorem imag_zero : imag (0 : Complexified V) = 0 := by simp [imag]

theorem real_smul (c : ℂ) (z : Complexified V) :
    realPart V (c • z) = c.re • realPart V z - c.im • imag z := by
  obtain ⟨u,v,rfl⟩ := decompose z
  simp only [smul_pair,realPart_ofPair,imag_ofPair]

theorem imag_smul (c : ℂ) (z : Complexified V) :
    imag (c • z) = c.re • imag z + c.im • realPart V z := by
  obtain ⟨u,v,rfl⟩ := decompose z
  simp only [smul_pair,realPart_ofPair,imag_ofPair]

theorem norm_sq (z : Complexified V) :
    ‖z‖ ^ 2 = ‖realPart V z‖ ^ 2 + ‖imag z‖ ^ 2 := by
  simpa only [assemble] using norm_ofPair_sq (realPart V z) (imag z)

theorem pairing (z w : Complexified V) :
    inner ℂ w z =
      ((inner ℝ (realPart V z) (realPart V w) + inner ℝ (imag z) (imag w) : ℝ) : ℂ) +
        Complex.I * ((inner ℝ (imag z) (realPart V w) - inner ℝ (realPart V z) (imag w) : ℝ) : ℂ) := by
  obtain ⟨u,v,rfl⟩ := decompose z
  obtain ⟨u',v',rfl⟩ := decompose w
  change Sobolev.pairing ℂ (ofPair u v) (ofPair u' v') = _
  rw [pairing_ofPair]
  simp only [realPart_ofPair,imag_ofPair,Sobolev.pairing]
  simp only [real_inner_comm u',real_inner_comm v']

/-- Complex linear extension of the specified real isometry in any finite rank. -/
def extend (L : V ≃ₗᵢ[ℝ] W) : Complexified V ≃ₗᵢ[ℂ] Complexified W where
  toFun z := ofPair (L (realPart V z)) (L (imag z))
  invFun z := ofPair (L.symm (realPart W z)) (L.symm (imag z))
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp only [map_add,imag_add,add_pair]
  map_smul' c z := by
    simp only [RingHom.id_apply,real_smul,imag_smul,map_sub,map_add,map_smul,smul_pair]
  norm_map' z := by
    have h := norm_ofPair_sq (L (realPart V z)) (L (imag z))
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,← norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem extend_pair (L : V ≃ₗᵢ[ℝ] W) (u v : V) :
    extend L (ofPair u v) = ofPair (L u) (L v) := by simp [extend]

end Curvature.Heat.Plane.Fibre
