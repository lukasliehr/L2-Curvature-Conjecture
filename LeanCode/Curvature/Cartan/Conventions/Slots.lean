import Curvature.Cartan.Conventions.Observer
import Curvature.Bel.Conventions.Weyl

/-!
# Scalar-extended contractions and curvature symmetries

Definition 122.1 (`st:cartan-wave:conventions`). The metric
coefficients stay real. Changing a single slot and contracting
two slots are linear over the scalar field of the entries.
-/

open Module
noncomputable section

namespace Curvature.Cartan

variable {V 𝕜 : Type*} [AddCommGroup V] [Module ℝ V] [RCLike 𝕜] {k : ℕ}

abbrev ArrayK (𝕜 : Type*) (k : ℕ) := (Fin k → Slot) → 𝕜

def changeIndex (𝕜 : Type*) [RCLike 𝕜] (G : Matrix Slot Slot ℝ) (i : Fin k) :
    ArrayK 𝕜 k →ₗ[𝕜] ArrayK 𝕜 k where
  toFun F J := ∑ a, (G (J i) a : 𝕜) * F (Function.update J i a)
  map_add' F H := by funext J; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c F := by funext J; simp [Finset.mul_sum,mul_left_comm]

def traceLeading (𝕜 : Type*) [RCLike 𝕜] (G : Matrix Slot Slot ℝ) (k : ℕ) :
    ArrayK 𝕜 (k+2) →ₗ[𝕜] ArrayK 𝕜 k where
  toFun F J := ∑ a, ∑ b, (G a b : 𝕜) * F (Fin.cons a (Fin.cons b J))
  map_add' F H := by funext J; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c F := by funext J; simp [Finset.mul_sum,mul_left_comm]

theorem changeIndex_comp (G H : Matrix Slot Slot ℝ) (i : Fin k) (F : ArrayK 𝕜 k) :
    changeIndex 𝕜 G i (changeIndex 𝕜 H i F) = changeIndex 𝕜 (G * H) i F := by
  funext J
  simp only [changeIndex,LinearMap.coe_mk,AddHom.coe_mk,Function.update_self,
    Function.update_idem,Matrix.mul_apply,RCLike.ofReal_sum,RCLike.ofReal_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem raise_lower {G : Matrix Slot Slot ℝ} (h : IsUnit G.det) (i : Fin k) (F : ArrayK 𝕜 k) :
    changeIndex 𝕜 G i (changeIndex 𝕜 G⁻¹ i F) = F ∧
    changeIndex 𝕜 G⁻¹ i (changeIndex 𝕜 G i F) = F := by
  rw [changeIndex_comp,changeIndex_comp,Matrix.mul_nonsing_inv _ h,Matrix.nonsing_inv_mul _ h]
  have he : changeIndex 𝕜 1 i F = F := by
    funext J
    simp [changeIndex,Matrix.one_apply,ite_mul]
  exact ⟨he,he⟩

def twoPairs (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module ℝ V] :
    Submodule 𝕜 (Form 𝕜 V 4) where
  carrier := {U | ∀ x y z w, U ![x,y,z,w] = -U ![y,x,z,w] ∧ U ![x,y,z,w] = -U ![x,y,w,z]}
  zero_mem' := by simp
  add_mem' := by
    intro F G h k x y z w
    constructor
    · rw [add_apply,add_apply,(h x y z w).1,(k x y z w).1,neg_add]
    · rw [add_apply,add_apply,(h x y z w).2,(k x y z w).2,neg_add]
  smul_mem' := by
    intro c F h x y z w
    constructor
    · rw [smul_apply,smul_apply,(h x y z w).1,smul_neg]
    · rw [smul_apply,smul_apply,(h x y z w).2,smul_neg]

structure Algebraic (F : Form 𝕜 V 4) : Prop where
  skew : F ∈ twoPairs 𝕜 V
  exchange : ∀ x y z w, F ![x,y,z,w] = F ![z,w,x,y]
  cyclic : ∀ x y z w, F ![x,y,z,w] + F ![x,z,w,y] + F ![x,w,y,z] = 0

def trace13 (F : Form 𝕜 V 4) (L : V ≃ₗ[ℝ] Dual ℝ V) (b : Basis Slot ℝ V) (y w : V) : 𝕜 :=
  ∑ i, ∑ j, ((Matrix.of fun p q => L (b p) (b q))⁻¹ i j : ℝ) • F ![b i,y,b j,w]

structure Weyl (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Form 𝕜 V 4) : Prop extends Algebraic F where
  trace : ∀ (b : Basis Slot ℝ V) y w, trace13 F L b y w = 0

end Curvature.Cartan
